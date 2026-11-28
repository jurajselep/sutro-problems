"""Check the same 15 character rows jointly with every cost-438 scalar row."""
from cover_probe import enumerate_rows, verify_row
from weighted_probe import profile, witness


if __name__ == "__main__":
    by_product_count = {}
    for products in (36, 37, 38):
        directions, edges = witness(40 - products)
        distinct = 120 - 2*products
        assert len(directions) == len(set(directions)) == distinct
        assert len(edges) == len({tuple(sorted((u, v))) for u, v, _ in edges}) == products
        ranks = profile(directions, edges)
        assert all(active == direction_rank == alternating_rank == 32
                   for _, active, direction_rank, alternating_rank in ranks)
        by_product_count[products] = distinct
        print("Products and distinct directions:", products, distinct)
    rows = enumerate_rows(438, True)
    for row in rows:
        verify_row(row, by_product_count[row[7]])
    print("All cap-438 rows admit a full-rank binary character assignment:", len(rows))
