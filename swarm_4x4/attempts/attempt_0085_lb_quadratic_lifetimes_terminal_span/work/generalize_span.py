from pathlib import Path
p = Path("candidate/lean/Matmul4x4/Proofs/FourUse.lean")
s = p.read_text()
a = s.index("theorem essMulWedgesExact_span_outputs ")
b = s.index("theorem essMulWedgesExact_len_ge_30 ", a)
old = s[a:b]
new = old.replace("essMulWedgesExact_span_outputs", "essMulWedgesExact_span_from_quads")
new = new.replace("(initWedges : List (LinVec × LinVec))", "(initQuads : List QuadForm)")
new = new.replace("(initWedges.map (fun uv => wedge uv.1 uv.2))", "initQuads")
new = new.replace("((initWedges ++ collectEssMulWedgesExact mem ops outLive).map (fun uv => wedge uv.1 uv.2))",
                  "(initQuads ++ (collectEssMulWedgesExact mem ops outLive).map (fun uv => wedge uv.1 uv.2))")
new = new.replace("((initWedges ++ stepWedges).map (fun uv => wedge uv.1 uv.2))",
                  "(initQuads ++ stepWedges.map (fun uv => wedge uv.1 uv.2))")
new = new.replace("(initWedges ++ stepWedges)", "(initQuads ++ stepWedges.map (fun uv => wedge uv.1 uv.2))")
new = new.replace("initWedges", "initQuads")
new = new.replace("(by rw [List.map_append]; exact List.mem_append_left _ hg)", "(List.mem_append_left _ hg)")
new = new.replace("rw [List.map_append]; apply List.mem_append_right; simp", "apply List.mem_append_right; simp")
new = new.replace("rw [hcoll_eq, ← List.append_assoc]", "rw [hcoll_eq, List.map_append, ← List.append_assoc]")
wrapper = old.split(" := by")[0] + """ := by
  intro mem finalMem cost finalCost outLive initWedges hrun hd hinit
  simpa only [List.map_append] using
    essMulWedgesExact_span_from_quads ops mem finalMem cost finalCost outLive
      (initWedges.map (fun uv => wedge uv.1 uv.2)) hrun hd hinit

"""
p.write_text(s[:a] + new + wrapper + s[b:])
