# Exact option membership in low-dimensional quotient extensions

Let W be the span of all retained product options (over the binary field), and let T be the span of the 16 outputs in the quotient by W. Write r for dim T. Each omitted product can contribute one chosen vector. Its value may be taken as zero if it contributes to no output.

If at most r+s omitted products suffice, their span in the quotient contains T and has dimension at most r+s. Its image in the further quotient by T therefore has dimension at most s. All selected options must have residues in a single subspace of that dimension. Pool the original quotient vectors whose residues belong to each candidate subspace, and check whether their span contains T. If every candidate fails, at least r+s+1 products are required. Pooling ignores individual event caps within a set of tier classes, so an accepting result for a cut is only a relaxation.

For s=0 only options in T are allowed. For s=1 the nonzero residue, if any, must be one of the available residues. The probe enumerates every such coset. For s=2 two available residues generate the plane, with possible third nonzero residue their XOR. If a successful extension uses a subspace of smaller dimension, an earlier check has already accepted it. The number of distinct options in a successful plane whose image has rank two must be at least r+2.

The independent replay uses the kernel of the projection onto the residue plane. Within each coset, differences from a chosen representative generate the combinations with even parity in that coset. A two-dimensional plane with all three nonzero cosets also allows the XOR of the three representatives. These generators and the zero-coset options account for every combination with zero residue. Lean checks the one-coset membership rule for abstract binary spans and applies it to the physical exact product list of a valid program.

Reproduce with `python3 work/event_prune.py`, `python3 work/tier_support.py`, `python3 work/tier_support.py --two`, `python3 work/audit.py --two` and `bash work/check.sh`.
