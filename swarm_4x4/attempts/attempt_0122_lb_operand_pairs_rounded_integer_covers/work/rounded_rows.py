"""Replay the frozen rank-loss enumeration against the all-tier operand-cover inequalities."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess

directory = Path(__file__).resolve().parent
scanner = directory.parents[2] / "scripts/extremal-scan"
columns = "c n0 n1 n4 m4 q4 t0 products q1 e4 r9 r16 r25 cancellations".split()
base_names = ["combined4", "combined9", "paired4", "paired9", "hall4", "hall9"]
additional_names = ["copy4", "cheap4", "copy9", "cheap9"]
bound_names = base_names + additional_names

def evaluate(row):
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = row
    h = 120 + c + (c + 3) // 4
    limits = [
        (2*h, n0 + m4 + 36 + 2*d + 4*p),
        (2*h, n0 + r9 + c + 10 + 2*d + 4*p),
        (h, 4 + m4 + n1 + d + 2*p),
        (h, r9 + c + n1 + d - 22 + 2*p),
        (32 + 2*h, c + 2*(4 + m4 + n0 + d) + 4*p),
        (32 + 2*h, c + 2*(r9 + c + n0 + d - 22) + 4*p),
    ]
    excluded = [name for name, (required, available) in zip(base_names, limits) if required > available]
    creation = {}
    for tier, budget in ((4, m4+4), (9, r9+c-22)):
        copy_target, copy_cap = 96+2*h, c+t0+n0+2*budget+2*p
        cheap_target, cheap_cap = 64+2*h, t0+budget+32+2*p
        alternate_target, alternate_cap = 2*h, n0+budget+32+4*p
        creation["copy"+str(tier)] = [copy_target, copy_cap]
        creation["cheap"+str(tier)] = {"base": [cheap_target, cheap_cap],
                                      "on_equality": [alternate_target, alternate_cap]}
        if copy_target > copy_cap:
            excluded.append("copy"+str(tier))
        if cheap_target > cheap_cap or cheap_target == cheap_cap and alternate_target > alternate_cap:
            excluded.append("cheap"+str(tier))
    # If both covers contain all distinct forms, each bounds that number (D).
    # Apply both original #103 thresholds, then separately add the S=9 combined cap.
    upper103 = min((n0 + m4 + 36 + 2*d)//2, 4+m4+n1+d, r9+c+n1+d-22)
    upper = min(upper103, (n0+r9+c+10+2*d)//2)
    lower = h - 2*p
    def parity_for(ceiling):
        return c == 0 and lower == ceiling and (p, ceiling) in {(35, 50), (36, 48)}
    return {"row": row, "excluded": excluded, "limits": dict(zip(base_names, limits)) | creation,
            "min_distinct": lower, "max_distinct_103": upper103, "max_distinct": upper,
            "paper_103": parity_for(upper103), "paper_103_plus_combined9": parity_for(upper)}

def replay(cap):
    raw = subprocess.check_output([scanner, "joint-reserve", "cases", str(cap), "--rank-loss"], text=True)
    results = [evaluate(list(map(int, line.split()))) for line in raw.splitlines() if line.strip()]
    survivors = [r for r in results if not r["excluded"]]
    return {"cap": cap, "raw": len(results), "survive_initial_six": sum(not set(r["excluded"]).intersection(base_names) for r in results), "survive_each": {name: sum(name not in r["excluded"] for r in results) for name in bound_names},
            "survive_joint": len(survivors), "joint_plus_original_parity": sum(not r["paper_103"] for r in survivors),
            "joint_plus_parity_with_combined9": sum(not r["paper_103_plus_combined9"] for r in survivors),
            "survivors_by_frequency_products": {str(k): v for k,v in Counter((r["row"][0], r["row"][7]) for r in survivors).items()},
            **({"rows": results} if cap == 443 else {})}

if __name__ == "__main__":
    result = {"columns": columns, "scanner_sha256": sha256(scanner.read_bytes()).hexdigest(), "caps": [replay(n) for n in (442,443,444,445)]}
    (directory / "rounded_rows.json").write_text(json.dumps(result, indent=2) + "\n")
    for cap in result["caps"]:
        print({k:v for k,v in cap.items() if k not in {"rows", "survivors_by_frequency_products"}})
        if cap["cap"] == 443:
            print(cap["survivors_by_frequency_products"])
            for row in cap["rows"]:
                if not row["excluded"] and not row["paper_103_plus_combined9"]:
                    print("Final conditional survivor:", row)
