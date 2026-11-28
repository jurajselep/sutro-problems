# Copy replacement for the tested shears

Let a target subtree represent P = sum over k in K of x_k y_k and its partner represent Q = sum over k in K of u_k y_k. The experiment stages x_k−u_k, evaluates P−Q using the original target tree, and inserts an addition of Q before the corrected result is consumed. The partner tree's values and consumers remain intact.

In any legal physical placement of this construction, replace every staging subtraction by a copy of x_k to the same destination. Replace each correcting addition by a copy from its target-tree operand to the same destination. Use the same addresses for all instructions and outputs and keep their order. The target tree now evaluates P, the correction forwards P, and the partner still evaluates Q. The set of written addresses and all storage positions are preserved. Every insertion loses one source read, so the resulting valid IR costs strictly less by the sum of the tier costs of the dropped reads. Reallocation may reduce its cost again.

This applies to a line shear or a common-subtree shear wherever the anchor computation is left intact and all consumers see the corrected target value. It does not cover algebraic rewrites that share or eliminate product gates, or reconstructions that eliminate independent partner intermediates. For the tested family any storage gain can be obtained with the corresponding copies.
