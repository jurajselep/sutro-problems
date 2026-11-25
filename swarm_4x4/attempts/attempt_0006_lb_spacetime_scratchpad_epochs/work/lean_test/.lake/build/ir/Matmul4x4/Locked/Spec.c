// Lean compiler output
// Module: Matmul4x4.Locked.Spec
// Imports: public import Init public meta import Init
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_List_range(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(lean_object*, lean_object*);
lean_object* l_List_zipWith___at___00List_zip_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
lean_object* l_instDecidableEqNat___boxed(lean_object*, lean_object*);
uint8_t l_instDecidableEqList___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_ceilSqrtAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_ceilSqrtAux___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_addrCost(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_copy_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_copy_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_add_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_add_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_sub_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_sub_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_mul_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_mul_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Matmul4x4.Spec.Inst.copy"};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__0 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__0_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__0_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__1 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__1_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__2 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__2_value;
static lean_once_cell_t lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3;
static lean_once_cell_t lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4;
static const lean_string_object lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Matmul4x4.Spec.Inst.add"};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__5 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__5_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__5_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__6 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__6_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__7 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__7_value;
static const lean_string_object lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Matmul4x4.Spec.Inst.sub"};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__8 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__8_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__8_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__9 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__9_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__10 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__10_value;
static const lean_string_object lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Matmul4x4.Spec.Inst.mul"};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__11 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__11_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__11_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__12 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__12_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__12_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__13 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__13_value;
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object lp_Matmul4x4_Matmul4x4_Spec_instReprInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst___closed__0 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst___closed__0_value;
LEAN_EXPORT const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprInst___closed__0_value;
LEAN_EXPORT uint8_t lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqInst_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqInst_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqInst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqInst___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Std_Format_joinSep___at___00List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1_spec__2___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Std_Format_joinSep___at___00List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1_spec__2(lean_object*, lean_object*);
static const lean_string_object lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__0 = (const lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__0_value;
static const lean_ctor_object lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__0_value)}};
static const lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__1 = (const lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__1_value;
static const lean_string_object lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__2 = (const lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__2_value;
static const lean_string_object lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__3 = (const lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__3_value;
static const lean_ctor_object lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__3_value)}};
static const lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__4 = (const lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__4_value;
static const lean_ctor_object lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__5 = (const lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__5_value;
static const lean_string_object lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__6 = (const lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__6_value;
static lean_once_cell_t lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__7;
static lean_once_cell_t lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__8;
static const lean_ctor_object lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__2_value)}};
static const lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__9 = (const lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__9_value;
static const lean_ctor_object lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__6_value)}};
static const lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__10 = (const lean_object*)&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__10_value;
LEAN_EXPORT lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Std_Format_joinSep___at___00List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Std_Format_joinSep___at___00List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0___redArg(lean_object*);
static const lean_string_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__0 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__0_value;
static const lean_string_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "inputs"};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__1 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__1_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__1_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__2 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__2_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__2_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__3 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__3_value;
static const lean_string_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__4 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__4_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__4_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__5 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__5_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__3_value),((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__5_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__6 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__6_value;
static lean_once_cell_t lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__7;
static const lean_string_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ops"};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__8 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__8_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__8_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__9 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__9_value;
static lean_once_cell_t lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__10;
static const lean_string_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "outputs"};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__11 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__11_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__11_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__12 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__12_value;
static lean_once_cell_t lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__13;
static const lean_string_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__14 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__14_value;
static lean_once_cell_t lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__15;
static lean_once_cell_t lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__16;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__0_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__17 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__17_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__14_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__18 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__18_value;
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___boxed(lean_object*, lean_object*);
static const lean_closure_object lp_Matmul4x4_Matmul4x4_Spec_instReprProgram___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram___closed__0 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram___closed__0_value;
LEAN_EXPORT const lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram___closed__0_value;
LEAN_EXPORT uint8_t lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqProgram_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqProgram_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqProgram(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqProgram___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_Matmul4x4_Matmul4x4_Spec_monomLt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_monomLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_Matmul4x4_List_beq___at___00Matmul4x4_Spec_polyInsert_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_beq___at___00Matmul4x4_Spec_polyInsert_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t lp_Matmul4x4_Matmul4x4_Spec_polyInsert___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyInsert___closed__0;
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyInsert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyAddSign_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyAddSign_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyAddSign(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyAddSign___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyAdd(lean_object*, lean_object*);
static lean_once_cell_t lp_Matmul4x4_Matmul4x4_Spec_polySub___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_Matmul4x4_Matmul4x4_Spec_polySub___closed__0;
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polySub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_insertSorted(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_monomMul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_monomMul___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_maxDeg_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_maxDeg_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_maxDeg(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_maxDeg___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyMulChecked_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyMulChecked_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyMulChecked_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyMulChecked_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Spec_polyMulChecked___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyMulChecked___closed__0 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_polyMulChecked___closed__0_value;
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyMulChecked(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyMulChecked___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_find_x3f___at___00Matmul4x4_Spec_memGet_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_find_x3f___at___00Matmul4x4_Spec_memGet_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_memGet(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_memGet___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_filterTR_loop___at___00Matmul4x4_Spec_memSet_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_filterTR_loop___at___00Matmul4x4_Spec_memSet_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_memSet(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_Matmul4x4_Matmul4x4_Spec_allDistinct(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_allDistinct___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_stepInst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_stepInst___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_runOps(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_collectOutputs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_collectOutputs___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_Matmul4x4_List_all___at___00Matmul4x4_Spec_simulate_spec__0(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_all___at___00Matmul4x4_Spec_simulate_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_simulate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_mapTR_loop___at___00Matmul4x4_Spec_symbolicInputs_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_symbolicInputs(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_symbolicInputs___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_mapTR_loop___at___00List_mapTR_loop___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_mapTR_loop___at___00List_mapTR_loop___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_mapTR_loop___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_mapTR_loop___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object lp_Matmul4x4_Matmul4x4_Spec_expectedMatmulOutputs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Spec_expectedMatmulOutputs___closed__0 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Spec_expectedMatmulOutputs___closed__0_value;
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_expectedMatmulOutputs(lean_object*);
LEAN_EXPORT uint8_t lp_Matmul4x4_List_beq___at___00List_beq___at___00Matmul4x4_Spec_scoreMatmul_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_beq___at___00List_beq___at___00Matmul4x4_Spec_scoreMatmul_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_Matmul4x4_List_beq___at___00Matmul4x4_Spec_scoreMatmul_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_beq___at___00Matmul4x4_Spec_scoreMatmul_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_scoreMatmul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReadCost(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_Program_cost_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_Program_cost_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Program_cost(lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_ceilSqrtAux(lean_object* v_x_1_, lean_object* v_x_2_, lean_object* v_x_3_){
_start:
{
lean_object* v_zero_4_; uint8_t v_isZero_5_; 
v_zero_4_ = lean_unsigned_to_nat(0u);
v_isZero_5_ = lean_nat_dec_eq(v_x_1_, v_zero_4_);
if (v_isZero_5_ == 1)
{
lean_dec(v_x_1_);
return v_x_3_;
}
else
{
lean_object* v___x_6_; uint8_t v___x_7_; 
v___x_6_ = lean_nat_mul(v_x_3_, v_x_3_);
v___x_7_ = lean_nat_dec_le(v_x_2_, v___x_6_);
lean_dec(v___x_6_);
if (v___x_7_ == 0)
{
lean_object* v_one_8_; lean_object* v_n_9_; lean_object* v___x_10_; 
v_one_8_ = lean_unsigned_to_nat(1u);
v_n_9_ = lean_nat_sub(v_x_1_, v_one_8_);
lean_dec(v_x_1_);
v___x_10_ = lean_nat_add(v_x_3_, v_one_8_);
lean_dec(v_x_3_);
v_x_1_ = v_n_9_;
v_x_3_ = v___x_10_;
goto _start;
}
else
{
lean_dec(v_x_1_);
return v_x_3_;
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_ceilSqrtAux___boxed(lean_object* v_x_12_, lean_object* v_x_13_, lean_object* v_x_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = lp_Matmul4x4_Matmul4x4_Spec_ceilSqrtAux(v_x_12_, v_x_13_, v_x_14_);
lean_dec(v_x_13_);
return v_res_15_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_addrCost(lean_object* v_a_16_){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_17_ = lean_unsigned_to_nat(1u);
lean_inc(v_a_16_);
v___x_18_ = lp_Matmul4x4_Matmul4x4_Spec_ceilSqrtAux(v_a_16_, v_a_16_, v___x_17_);
lean_dec(v_a_16_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorIdx___impl(lean_object* v_x_19_){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = lean_obj_tag_nat(v_x_19_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorIdx___impl___boxed(lean_object* v_x_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorIdx___impl(v_x_21_);
lean_dec_ref(v_x_21_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim___redArg(lean_object* v_t_23_, lean_object* v_k_24_){
_start:
{
if (lean_obj_tag(v_t_23_) == 0)
{
lean_object* v_dst_25_; lean_object* v_src_26_; lean_object* v___x_27_; 
v_dst_25_ = lean_ctor_get(v_t_23_, 0);
lean_inc(v_dst_25_);
v_src_26_ = lean_ctor_get(v_t_23_, 1);
lean_inc(v_src_26_);
lean_dec_ref_known(v_t_23_, 2);
v___x_27_ = lean_apply_2(v_k_24_, v_dst_25_, v_src_26_);
return v___x_27_;
}
else
{
lean_object* v_dst_28_; lean_object* v_s1_29_; lean_object* v_s2_30_; lean_object* v___x_31_; 
v_dst_28_ = lean_ctor_get(v_t_23_, 0);
lean_inc(v_dst_28_);
v_s1_29_ = lean_ctor_get(v_t_23_, 1);
lean_inc(v_s1_29_);
v_s2_30_ = lean_ctor_get(v_t_23_, 2);
lean_inc(v_s2_30_);
lean_dec_ref(v_t_23_);
v___x_31_ = lean_apply_3(v_k_24_, v_dst_28_, v_s1_29_, v_s2_30_);
return v___x_31_;
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim(lean_object* v_motive_32_, lean_object* v_ctorIdx_33_, lean_object* v_t_34_, lean_object* v_h_35_, lean_object* v_k_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim___redArg(v_t_34_, v_k_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim___boxed(lean_object* v_motive_38_, lean_object* v_ctorIdx_39_, lean_object* v_t_40_, lean_object* v_h_41_, lean_object* v_k_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim(v_motive_38_, v_ctorIdx_39_, v_t_40_, v_h_41_, v_k_42_);
lean_dec(v_ctorIdx_39_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_copy_elim___redArg(lean_object* v_t_44_, lean_object* v_copy_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim___redArg(v_t_44_, v_copy_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_copy_elim(lean_object* v_motive_47_, lean_object* v_t_48_, lean_object* v_h_49_, lean_object* v_copy_50_){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim___redArg(v_t_48_, v_copy_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_add_elim___redArg(lean_object* v_t_52_, lean_object* v_add_53_){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim___redArg(v_t_52_, v_add_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_add_elim(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_add_58_){
_start:
{
lean_object* v___x_59_; 
v___x_59_ = lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim___redArg(v_t_56_, v_add_58_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_sub_elim___redArg(lean_object* v_t_60_, lean_object* v_sub_61_){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim___redArg(v_t_60_, v_sub_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_sub_elim(lean_object* v_motive_63_, lean_object* v_t_64_, lean_object* v_h_65_, lean_object* v_sub_66_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim___redArg(v_t_64_, v_sub_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_mul_elim___redArg(lean_object* v_t_68_, lean_object* v_mul_69_){
_start:
{
lean_object* v___x_70_; 
v___x_70_ = lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim___redArg(v_t_68_, v_mul_69_);
return v___x_70_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Inst_mul_elim(lean_object* v_motive_71_, lean_object* v_t_72_, lean_object* v_h_73_, lean_object* v_mul_74_){
_start:
{
lean_object* v___x_75_; 
v___x_75_ = lp_Matmul4x4_Matmul4x4_Spec_Inst_ctorElim___redArg(v_t_72_, v_mul_74_);
return v___x_75_;
}
}
static lean_object* _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3(void){
_start:
{
lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_82_ = lean_unsigned_to_nat(2u);
v___x_83_ = lean_nat_to_int(v___x_82_);
return v___x_83_;
}
}
static lean_object* _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4(void){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_84_ = lean_unsigned_to_nat(1u);
v___x_85_ = lean_nat_to_int(v___x_84_);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr(lean_object* v_x_104_, lean_object* v_prec_105_){
_start:
{
switch(lean_obj_tag(v_x_104_))
{
case 0:
{
lean_object* v_dst_106_; lean_object* v_src_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_132_; 
v_dst_106_ = lean_ctor_get(v_x_104_, 0);
v_src_107_ = lean_ctor_get(v_x_104_, 1);
v_isSharedCheck_132_ = !lean_is_exclusive(v_x_104_);
if (v_isSharedCheck_132_ == 0)
{
v___x_109_ = v_x_104_;
v_isShared_110_ = v_isSharedCheck_132_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_src_107_);
lean_inc(v_dst_106_);
lean_dec(v_x_104_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_132_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v___y_112_; lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_128_ = lean_unsigned_to_nat(1024u);
v___x_129_ = lean_nat_dec_le(v___x_128_, v_prec_105_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; 
v___x_130_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3, &lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3);
v___y_112_ = v___x_130_;
goto v___jp_111_;
}
else
{
lean_object* v___x_131_; 
v___x_131_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4, &lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4);
v___y_112_ = v___x_131_;
goto v___jp_111_;
}
v___jp_111_:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_118_; 
v___x_113_ = lean_box(1);
v___x_114_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__2));
v___x_115_ = l_Nat_reprFast(v_dst_106_);
v___x_116_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_116_, 0, v___x_115_);
if (v_isShared_110_ == 0)
{
lean_ctor_set_tag(v___x_109_, 5);
lean_ctor_set(v___x_109_, 1, v___x_116_);
lean_ctor_set(v___x_109_, 0, v___x_114_);
v___x_118_ = v___x_109_;
goto v_reusejp_117_;
}
else
{
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v___x_114_);
lean_ctor_set(v_reuseFailAlloc_127_, 1, v___x_116_);
v___x_118_ = v_reuseFailAlloc_127_;
goto v_reusejp_117_;
}
v_reusejp_117_:
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_119_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
lean_ctor_set(v___x_119_, 1, v___x_113_);
v___x_120_ = l_Nat_reprFast(v_src_107_);
v___x_121_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_121_, 0, v___x_120_);
v___x_122_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_122_, 0, v___x_119_);
lean_ctor_set(v___x_122_, 1, v___x_121_);
lean_inc(v___y_112_);
v___x_123_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_123_, 0, v___y_112_);
lean_ctor_set(v___x_123_, 1, v___x_122_);
v___x_124_ = 0;
v___x_125_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_125_, 0, v___x_123_);
lean_ctor_set_uint8(v___x_125_, sizeof(void*)*1, v___x_124_);
v___x_126_ = l_Repr_addAppParen(v___x_125_, v_prec_105_);
return v___x_126_;
}
}
}
}
case 1:
{
lean_object* v_dst_133_; lean_object* v_s1_134_; lean_object* v_s2_135_; lean_object* v___y_137_; lean_object* v___x_155_; uint8_t v___x_156_; 
v_dst_133_ = lean_ctor_get(v_x_104_, 0);
lean_inc(v_dst_133_);
v_s1_134_ = lean_ctor_get(v_x_104_, 1);
lean_inc(v_s1_134_);
v_s2_135_ = lean_ctor_get(v_x_104_, 2);
lean_inc(v_s2_135_);
lean_dec_ref_known(v_x_104_, 3);
v___x_155_ = lean_unsigned_to_nat(1024u);
v___x_156_ = lean_nat_dec_le(v___x_155_, v_prec_105_);
if (v___x_156_ == 0)
{
lean_object* v___x_157_; 
v___x_157_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3, &lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3);
v___y_137_ = v___x_157_;
goto v___jp_136_;
}
else
{
lean_object* v___x_158_; 
v___x_158_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4, &lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4);
v___y_137_ = v___x_158_;
goto v___jp_136_;
}
v___jp_136_:
{
lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; uint8_t v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_138_ = lean_box(1);
v___x_139_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__7));
v___x_140_ = l_Nat_reprFast(v_dst_133_);
v___x_141_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_141_, 0, v___x_140_);
v___x_142_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_139_);
lean_ctor_set(v___x_142_, 1, v___x_141_);
v___x_143_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_143_, 0, v___x_142_);
lean_ctor_set(v___x_143_, 1, v___x_138_);
v___x_144_ = l_Nat_reprFast(v_s1_134_);
v___x_145_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_145_, 0, v___x_144_);
v___x_146_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_146_, 0, v___x_143_);
lean_ctor_set(v___x_146_, 1, v___x_145_);
v___x_147_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_147_, 0, v___x_146_);
lean_ctor_set(v___x_147_, 1, v___x_138_);
v___x_148_ = l_Nat_reprFast(v_s2_135_);
v___x_149_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_149_, 0, v___x_148_);
v___x_150_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_150_, 0, v___x_147_);
lean_ctor_set(v___x_150_, 1, v___x_149_);
lean_inc(v___y_137_);
v___x_151_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_151_, 0, v___y_137_);
lean_ctor_set(v___x_151_, 1, v___x_150_);
v___x_152_ = 0;
v___x_153_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_153_, 0, v___x_151_);
lean_ctor_set_uint8(v___x_153_, sizeof(void*)*1, v___x_152_);
v___x_154_ = l_Repr_addAppParen(v___x_153_, v_prec_105_);
return v___x_154_;
}
}
case 2:
{
lean_object* v_dst_159_; lean_object* v_s1_160_; lean_object* v_s2_161_; lean_object* v___y_163_; lean_object* v___x_181_; uint8_t v___x_182_; 
v_dst_159_ = lean_ctor_get(v_x_104_, 0);
lean_inc(v_dst_159_);
v_s1_160_ = lean_ctor_get(v_x_104_, 1);
lean_inc(v_s1_160_);
v_s2_161_ = lean_ctor_get(v_x_104_, 2);
lean_inc(v_s2_161_);
lean_dec_ref_known(v_x_104_, 3);
v___x_181_ = lean_unsigned_to_nat(1024u);
v___x_182_ = lean_nat_dec_le(v___x_181_, v_prec_105_);
if (v___x_182_ == 0)
{
lean_object* v___x_183_; 
v___x_183_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3, &lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3);
v___y_163_ = v___x_183_;
goto v___jp_162_;
}
else
{
lean_object* v___x_184_; 
v___x_184_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4, &lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4);
v___y_163_ = v___x_184_;
goto v___jp_162_;
}
v___jp_162_:
{
lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; uint8_t v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_164_ = lean_box(1);
v___x_165_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__10));
v___x_166_ = l_Nat_reprFast(v_dst_159_);
v___x_167_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_167_, 0, v___x_166_);
v___x_168_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_168_, 0, v___x_165_);
lean_ctor_set(v___x_168_, 1, v___x_167_);
v___x_169_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_169_, 0, v___x_168_);
lean_ctor_set(v___x_169_, 1, v___x_164_);
v___x_170_ = l_Nat_reprFast(v_s1_160_);
v___x_171_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_171_, 0, v___x_170_);
v___x_172_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_172_, 0, v___x_169_);
lean_ctor_set(v___x_172_, 1, v___x_171_);
v___x_173_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
lean_ctor_set(v___x_173_, 1, v___x_164_);
v___x_174_ = l_Nat_reprFast(v_s2_161_);
v___x_175_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_175_, 0, v___x_174_);
v___x_176_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_176_, 0, v___x_173_);
lean_ctor_set(v___x_176_, 1, v___x_175_);
lean_inc(v___y_163_);
v___x_177_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_177_, 0, v___y_163_);
lean_ctor_set(v___x_177_, 1, v___x_176_);
v___x_178_ = 0;
v___x_179_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_179_, 0, v___x_177_);
lean_ctor_set_uint8(v___x_179_, sizeof(void*)*1, v___x_178_);
v___x_180_ = l_Repr_addAppParen(v___x_179_, v_prec_105_);
return v___x_180_;
}
}
default: 
{
lean_object* v_dst_185_; lean_object* v_s1_186_; lean_object* v_s2_187_; lean_object* v___y_189_; lean_object* v___x_207_; uint8_t v___x_208_; 
v_dst_185_ = lean_ctor_get(v_x_104_, 0);
lean_inc(v_dst_185_);
v_s1_186_ = lean_ctor_get(v_x_104_, 1);
lean_inc(v_s1_186_);
v_s2_187_ = lean_ctor_get(v_x_104_, 2);
lean_inc(v_s2_187_);
lean_dec_ref_known(v_x_104_, 3);
v___x_207_ = lean_unsigned_to_nat(1024u);
v___x_208_ = lean_nat_dec_le(v___x_207_, v_prec_105_);
if (v___x_208_ == 0)
{
lean_object* v___x_209_; 
v___x_209_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3, &lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__3);
v___y_189_ = v___x_209_;
goto v___jp_188_;
}
else
{
lean_object* v___x_210_; 
v___x_210_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4, &lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4);
v___y_189_ = v___x_210_;
goto v___jp_188_;
}
v___jp_188_:
{
lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; uint8_t v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_190_ = lean_box(1);
v___x_191_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__13));
v___x_192_ = l_Nat_reprFast(v_dst_185_);
v___x_193_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_193_, 0, v___x_192_);
v___x_194_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_194_, 0, v___x_191_);
lean_ctor_set(v___x_194_, 1, v___x_193_);
v___x_195_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_195_, 0, v___x_194_);
lean_ctor_set(v___x_195_, 1, v___x_190_);
v___x_196_ = l_Nat_reprFast(v_s1_186_);
v___x_197_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_197_, 0, v___x_196_);
v___x_198_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_198_, 0, v___x_195_);
lean_ctor_set(v___x_198_, 1, v___x_197_);
v___x_199_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_199_, 0, v___x_198_);
lean_ctor_set(v___x_199_, 1, v___x_190_);
v___x_200_ = l_Nat_reprFast(v_s2_187_);
v___x_201_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_201_, 0, v___x_200_);
v___x_202_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_202_, 0, v___x_199_);
lean_ctor_set(v___x_202_, 1, v___x_201_);
lean_inc(v___y_189_);
v___x_203_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_203_, 0, v___y_189_);
lean_ctor_set(v___x_203_, 1, v___x_202_);
v___x_204_ = 0;
v___x_205_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_205_, 0, v___x_203_);
lean_ctor_set_uint8(v___x_205_, sizeof(void*)*1, v___x_204_);
v___x_206_ = l_Repr_addAppParen(v___x_205_, v_prec_105_);
return v___x_206_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___boxed(lean_object* v_x_211_, lean_object* v_prec_212_){
_start:
{
lean_object* v_res_213_; 
v_res_213_ = lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr(v_x_211_, v_prec_212_);
lean_dec(v_prec_212_);
return v_res_213_;
}
}
LEAN_EXPORT uint8_t lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqInst_decEq(lean_object* v_x_216_, lean_object* v_x_217_){
_start:
{
switch(lean_obj_tag(v_x_216_))
{
case 0:
{
if (lean_obj_tag(v_x_217_) == 0)
{
lean_object* v_dst_218_; lean_object* v_src_219_; lean_object* v_dst_220_; lean_object* v_src_221_; uint8_t v___x_222_; 
v_dst_218_ = lean_ctor_get(v_x_216_, 0);
v_src_219_ = lean_ctor_get(v_x_216_, 1);
v_dst_220_ = lean_ctor_get(v_x_217_, 0);
v_src_221_ = lean_ctor_get(v_x_217_, 1);
v___x_222_ = lean_nat_dec_eq(v_dst_218_, v_dst_220_);
if (v___x_222_ == 0)
{
return v___x_222_;
}
else
{
uint8_t v___x_223_; 
v___x_223_ = lean_nat_dec_eq(v_src_219_, v_src_221_);
return v___x_223_;
}
}
else
{
uint8_t v___x_224_; 
v___x_224_ = 0;
return v___x_224_;
}
}
case 1:
{
if (lean_obj_tag(v_x_217_) == 1)
{
lean_object* v_dst_225_; lean_object* v_s1_226_; lean_object* v_s2_227_; lean_object* v_dst_228_; lean_object* v_s1_229_; lean_object* v_s2_230_; uint8_t v___x_231_; 
v_dst_225_ = lean_ctor_get(v_x_216_, 0);
v_s1_226_ = lean_ctor_get(v_x_216_, 1);
v_s2_227_ = lean_ctor_get(v_x_216_, 2);
v_dst_228_ = lean_ctor_get(v_x_217_, 0);
v_s1_229_ = lean_ctor_get(v_x_217_, 1);
v_s2_230_ = lean_ctor_get(v_x_217_, 2);
v___x_231_ = lean_nat_dec_eq(v_dst_225_, v_dst_228_);
if (v___x_231_ == 0)
{
return v___x_231_;
}
else
{
uint8_t v___x_232_; 
v___x_232_ = lean_nat_dec_eq(v_s1_226_, v_s1_229_);
if (v___x_232_ == 0)
{
return v___x_232_;
}
else
{
uint8_t v___x_233_; 
v___x_233_ = lean_nat_dec_eq(v_s2_227_, v_s2_230_);
return v___x_233_;
}
}
}
else
{
uint8_t v___x_234_; 
v___x_234_ = 0;
return v___x_234_;
}
}
case 2:
{
if (lean_obj_tag(v_x_217_) == 2)
{
lean_object* v_dst_235_; lean_object* v_s1_236_; lean_object* v_s2_237_; lean_object* v_dst_238_; lean_object* v_s1_239_; lean_object* v_s2_240_; uint8_t v___x_241_; 
v_dst_235_ = lean_ctor_get(v_x_216_, 0);
v_s1_236_ = lean_ctor_get(v_x_216_, 1);
v_s2_237_ = lean_ctor_get(v_x_216_, 2);
v_dst_238_ = lean_ctor_get(v_x_217_, 0);
v_s1_239_ = lean_ctor_get(v_x_217_, 1);
v_s2_240_ = lean_ctor_get(v_x_217_, 2);
v___x_241_ = lean_nat_dec_eq(v_dst_235_, v_dst_238_);
if (v___x_241_ == 0)
{
return v___x_241_;
}
else
{
uint8_t v___x_242_; 
v___x_242_ = lean_nat_dec_eq(v_s1_236_, v_s1_239_);
if (v___x_242_ == 0)
{
return v___x_242_;
}
else
{
uint8_t v___x_243_; 
v___x_243_ = lean_nat_dec_eq(v_s2_237_, v_s2_240_);
return v___x_243_;
}
}
}
else
{
uint8_t v___x_244_; 
v___x_244_ = 0;
return v___x_244_;
}
}
default: 
{
if (lean_obj_tag(v_x_217_) == 3)
{
lean_object* v_dst_245_; lean_object* v_s1_246_; lean_object* v_s2_247_; lean_object* v_dst_248_; lean_object* v_s1_249_; lean_object* v_s2_250_; uint8_t v___x_251_; 
v_dst_245_ = lean_ctor_get(v_x_216_, 0);
v_s1_246_ = lean_ctor_get(v_x_216_, 1);
v_s2_247_ = lean_ctor_get(v_x_216_, 2);
v_dst_248_ = lean_ctor_get(v_x_217_, 0);
v_s1_249_ = lean_ctor_get(v_x_217_, 1);
v_s2_250_ = lean_ctor_get(v_x_217_, 2);
v___x_251_ = lean_nat_dec_eq(v_dst_245_, v_dst_248_);
if (v___x_251_ == 0)
{
return v___x_251_;
}
else
{
uint8_t v___x_252_; 
v___x_252_ = lean_nat_dec_eq(v_s1_246_, v_s1_249_);
if (v___x_252_ == 0)
{
return v___x_252_;
}
else
{
uint8_t v___x_253_; 
v___x_253_ = lean_nat_dec_eq(v_s2_247_, v_s2_250_);
return v___x_253_;
}
}
}
else
{
uint8_t v___x_254_; 
v___x_254_ = 0;
return v___x_254_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqInst_decEq___boxed(lean_object* v_x_255_, lean_object* v_x_256_){
_start:
{
uint8_t v_res_257_; lean_object* v_r_258_; 
v_res_257_ = lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqInst_decEq(v_x_255_, v_x_256_);
lean_dec_ref(v_x_256_);
lean_dec_ref(v_x_255_);
v_r_258_ = lean_box(v_res_257_);
return v_r_258_;
}
}
LEAN_EXPORT uint8_t lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqInst(lean_object* v_x_259_, lean_object* v_x_260_){
_start:
{
uint8_t v___x_261_; 
v___x_261_ = lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqInst_decEq(v_x_259_, v_x_260_);
return v___x_261_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqInst___boxed(lean_object* v_x_262_, lean_object* v_x_263_){
_start:
{
uint8_t v_res_264_; lean_object* v_r_265_; 
v_res_264_ = lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqInst(v_x_262_, v_x_263_);
lean_dec_ref(v_x_263_);
lean_dec_ref(v_x_262_);
v_r_265_ = lean_box(v_res_264_);
return v_r_265_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Std_Format_joinSep___at___00List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1_spec__2___lam__0(lean_object* v___y_266_){
_start:
{
lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_267_ = lean_unsigned_to_nat(0u);
v___x_268_ = lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr(v___y_266_, v___x_267_);
return v___x_268_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1_spec__2_spec__4_spec__6(lean_object* v_x_269_, lean_object* v_x_270_, lean_object* v_x_271_){
_start:
{
if (lean_obj_tag(v_x_271_) == 0)
{
lean_dec(v_x_269_);
return v_x_270_;
}
else
{
lean_object* v_head_272_; lean_object* v_tail_273_; lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_284_; 
v_head_272_ = lean_ctor_get(v_x_271_, 0);
v_tail_273_ = lean_ctor_get(v_x_271_, 1);
v_isSharedCheck_284_ = !lean_is_exclusive(v_x_271_);
if (v_isSharedCheck_284_ == 0)
{
v___x_275_ = v_x_271_;
v_isShared_276_ = v_isSharedCheck_284_;
goto v_resetjp_274_;
}
else
{
lean_inc(v_tail_273_);
lean_inc(v_head_272_);
lean_dec(v_x_271_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_284_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
lean_object* v___x_278_; 
lean_inc(v_x_269_);
if (v_isShared_276_ == 0)
{
lean_ctor_set_tag(v___x_275_, 5);
lean_ctor_set(v___x_275_, 1, v_x_269_);
lean_ctor_set(v___x_275_, 0, v_x_270_);
v___x_278_ = v___x_275_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v_x_270_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v_x_269_);
v___x_278_ = v_reuseFailAlloc_283_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_279_ = lean_unsigned_to_nat(0u);
v___x_280_ = lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr(v_head_272_, v___x_279_);
v___x_281_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_281_, 0, v___x_278_);
lean_ctor_set(v___x_281_, 1, v___x_280_);
v_x_270_ = v___x_281_;
v_x_271_ = v_tail_273_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1_spec__2_spec__4(lean_object* v_x_285_, lean_object* v_x_286_, lean_object* v_x_287_){
_start:
{
if (lean_obj_tag(v_x_287_) == 0)
{
lean_dec(v_x_285_);
return v_x_286_;
}
else
{
lean_object* v_head_288_; lean_object* v_tail_289_; lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_300_; 
v_head_288_ = lean_ctor_get(v_x_287_, 0);
v_tail_289_ = lean_ctor_get(v_x_287_, 1);
v_isSharedCheck_300_ = !lean_is_exclusive(v_x_287_);
if (v_isSharedCheck_300_ == 0)
{
v___x_291_ = v_x_287_;
v_isShared_292_ = v_isSharedCheck_300_;
goto v_resetjp_290_;
}
else
{
lean_inc(v_tail_289_);
lean_inc(v_head_288_);
lean_dec(v_x_287_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_300_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
lean_object* v___x_294_; 
lean_inc(v_x_285_);
if (v_isShared_292_ == 0)
{
lean_ctor_set_tag(v___x_291_, 5);
lean_ctor_set(v___x_291_, 1, v_x_285_);
lean_ctor_set(v___x_291_, 0, v_x_286_);
v___x_294_ = v___x_291_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v_x_286_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v_x_285_);
v___x_294_ = v_reuseFailAlloc_299_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_295_ = lean_unsigned_to_nat(0u);
v___x_296_ = lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr(v_head_288_, v___x_295_);
v___x_297_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_297_, 0, v___x_294_);
lean_ctor_set(v___x_297_, 1, v___x_296_);
v___x_298_ = lp_Matmul4x4_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1_spec__2_spec__4_spec__6(v_x_285_, v___x_297_, v_tail_289_);
return v___x_298_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Std_Format_joinSep___at___00List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1_spec__2(lean_object* v_x_301_, lean_object* v_x_302_){
_start:
{
if (lean_obj_tag(v_x_301_) == 0)
{
lean_object* v___x_303_; 
lean_dec(v_x_302_);
v___x_303_ = lean_box(0);
return v___x_303_;
}
else
{
lean_object* v_tail_304_; 
v_tail_304_ = lean_ctor_get(v_x_301_, 1);
if (lean_obj_tag(v_tail_304_) == 0)
{
lean_object* v_head_305_; lean_object* v___x_306_; 
lean_dec(v_x_302_);
v_head_305_ = lean_ctor_get(v_x_301_, 0);
lean_inc(v_head_305_);
lean_dec_ref_known(v_x_301_, 2);
v___x_306_ = lp_Matmul4x4_Std_Format_joinSep___at___00List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1_spec__2___lam__0(v_head_305_);
return v___x_306_;
}
else
{
lean_object* v_head_307_; lean_object* v___x_308_; lean_object* v___x_309_; 
lean_inc(v_tail_304_);
v_head_307_ = lean_ctor_get(v_x_301_, 0);
lean_inc(v_head_307_);
lean_dec_ref_known(v_x_301_, 2);
v___x_308_ = lp_Matmul4x4_Std_Format_joinSep___at___00List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1_spec__2___lam__0(v_head_307_);
v___x_309_ = lp_Matmul4x4_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1_spec__2_spec__4(v_x_302_, v___x_308_, v_tail_304_);
return v___x_309_;
}
}
}
}
static lean_object* _init_lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__7(void){
_start:
{
lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_321_ = ((lean_object*)(lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__2));
v___x_322_ = lean_string_length(v___x_321_);
return v___x_322_;
}
}
static lean_object* _init_lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__8(void){
_start:
{
lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_323_ = lean_obj_once(&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__7, &lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__7_once, _init_lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__7);
v___x_324_ = lean_nat_to_int(v___x_323_);
return v___x_324_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg(lean_object* v_a_329_){
_start:
{
if (lean_obj_tag(v_a_329_) == 0)
{
lean_object* v___x_330_; 
v___x_330_ = ((lean_object*)(lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__1));
return v___x_330_;
}
else
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; uint8_t v___x_339_; lean_object* v___x_340_; 
v___x_331_ = ((lean_object*)(lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__5));
v___x_332_ = lp_Matmul4x4_Std_Format_joinSep___at___00List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1_spec__2(v_a_329_, v___x_331_);
v___x_333_ = lean_obj_once(&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__8, &lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__8_once, _init_lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__8);
v___x_334_ = ((lean_object*)(lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__9));
v___x_335_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
lean_ctor_set(v___x_335_, 1, v___x_332_);
v___x_336_ = ((lean_object*)(lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__10));
v___x_337_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_337_, 0, v___x_335_);
lean_ctor_set(v___x_337_, 1, v___x_336_);
v___x_338_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_338_, 0, v___x_333_);
lean_ctor_set(v___x_338_, 1, v___x_337_);
v___x_339_ = 0;
v___x_340_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_340_, 0, v___x_338_);
lean_ctor_set_uint8(v___x_340_, sizeof(void*)*1, v___x_339_);
return v___x_340_;
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Std_Format_joinSep___at___00List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0_spec__0___lam__0(lean_object* v___y_341_){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_342_ = l_Nat_reprFast(v___y_341_);
v___x_343_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_343_, 0, v___x_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_344_, lean_object* v_x_345_, lean_object* v_x_346_){
_start:
{
if (lean_obj_tag(v_x_346_) == 0)
{
lean_dec(v_x_344_);
return v_x_345_;
}
else
{
lean_object* v_head_347_; lean_object* v_tail_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_359_; 
v_head_347_ = lean_ctor_get(v_x_346_, 0);
v_tail_348_ = lean_ctor_get(v_x_346_, 1);
v_isSharedCheck_359_ = !lean_is_exclusive(v_x_346_);
if (v_isSharedCheck_359_ == 0)
{
v___x_350_ = v_x_346_;
v_isShared_351_ = v_isSharedCheck_359_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_tail_348_);
lean_inc(v_head_347_);
lean_dec(v_x_346_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_359_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_353_; 
lean_inc(v_x_344_);
if (v_isShared_351_ == 0)
{
lean_ctor_set_tag(v___x_350_, 5);
lean_ctor_set(v___x_350_, 1, v_x_344_);
lean_ctor_set(v___x_350_, 0, v_x_345_);
v___x_353_ = v___x_350_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v_x_345_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v_x_344_);
v___x_353_ = v_reuseFailAlloc_358_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v___x_354_ = l_Nat_reprFast(v_head_347_);
v___x_355_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
v___x_356_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_356_, 0, v___x_353_);
lean_ctor_set(v___x_356_, 1, v___x_355_);
v_x_345_ = v___x_356_;
v_x_346_ = v_tail_348_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0_spec__0_spec__1(lean_object* v_x_360_, lean_object* v_x_361_, lean_object* v_x_362_){
_start:
{
if (lean_obj_tag(v_x_362_) == 0)
{
lean_dec(v_x_360_);
return v_x_361_;
}
else
{
lean_object* v_head_363_; lean_object* v_tail_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_375_; 
v_head_363_ = lean_ctor_get(v_x_362_, 0);
v_tail_364_ = lean_ctor_get(v_x_362_, 1);
v_isSharedCheck_375_ = !lean_is_exclusive(v_x_362_);
if (v_isSharedCheck_375_ == 0)
{
v___x_366_ = v_x_362_;
v_isShared_367_ = v_isSharedCheck_375_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_tail_364_);
lean_inc(v_head_363_);
lean_dec(v_x_362_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_375_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
lean_object* v___x_369_; 
lean_inc(v_x_360_);
if (v_isShared_367_ == 0)
{
lean_ctor_set_tag(v___x_366_, 5);
lean_ctor_set(v___x_366_, 1, v_x_360_);
lean_ctor_set(v___x_366_, 0, v_x_361_);
v___x_369_ = v___x_366_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v_x_361_);
lean_ctor_set(v_reuseFailAlloc_374_, 1, v_x_360_);
v___x_369_ = v_reuseFailAlloc_374_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_370_ = l_Nat_reprFast(v_head_363_);
v___x_371_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_371_, 0, v___x_370_);
v___x_372_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_372_, 0, v___x_369_);
lean_ctor_set(v___x_372_, 1, v___x_371_);
v___x_373_ = lp_Matmul4x4_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0_spec__0_spec__1_spec__3(v_x_360_, v___x_372_, v_tail_364_);
return v___x_373_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Std_Format_joinSep___at___00List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0_spec__0(lean_object* v_x_376_, lean_object* v_x_377_){
_start:
{
if (lean_obj_tag(v_x_376_) == 0)
{
lean_object* v___x_378_; 
lean_dec(v_x_377_);
v___x_378_ = lean_box(0);
return v___x_378_;
}
else
{
lean_object* v_tail_379_; 
v_tail_379_ = lean_ctor_get(v_x_376_, 1);
if (lean_obj_tag(v_tail_379_) == 0)
{
lean_object* v_head_380_; lean_object* v___x_381_; 
lean_dec(v_x_377_);
v_head_380_ = lean_ctor_get(v_x_376_, 0);
lean_inc(v_head_380_);
lean_dec_ref_known(v_x_376_, 2);
v___x_381_ = lp_Matmul4x4_Std_Format_joinSep___at___00List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0_spec__0___lam__0(v_head_380_);
return v___x_381_;
}
else
{
lean_object* v_head_382_; lean_object* v___x_383_; lean_object* v___x_384_; 
lean_inc(v_tail_379_);
v_head_382_ = lean_ctor_get(v_x_376_, 0);
lean_inc(v_head_382_);
lean_dec_ref_known(v_x_376_, 2);
v___x_383_ = lp_Matmul4x4_Std_Format_joinSep___at___00List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0_spec__0___lam__0(v_head_382_);
v___x_384_ = lp_Matmul4x4_List_foldl___at___00Std_Format_joinSep___at___00List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0_spec__0_spec__1(v_x_377_, v___x_383_, v_tail_379_);
return v___x_384_;
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0___redArg(lean_object* v_a_385_){
_start:
{
if (lean_obj_tag(v_a_385_) == 0)
{
lean_object* v___x_386_; 
v___x_386_ = ((lean_object*)(lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__1));
return v___x_386_;
}
else
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_387_ = ((lean_object*)(lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__5));
v___x_388_ = lp_Matmul4x4_Std_Format_joinSep___at___00List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0_spec__0(v_a_385_, v___x_387_);
v___x_389_ = lean_obj_once(&lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__8, &lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__8_once, _init_lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__8);
v___x_390_ = ((lean_object*)(lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__9));
v___x_391_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_391_, 0, v___x_390_);
lean_ctor_set(v___x_391_, 1, v___x_388_);
v___x_392_ = ((lean_object*)(lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__10));
v___x_393_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_393_, 0, v___x_391_);
lean_ctor_set(v___x_393_, 1, v___x_392_);
v___x_394_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_394_, 0, v___x_389_);
lean_ctor_set(v___x_394_, 1, v___x_393_);
v___x_395_ = l_Std_Format_fill(v___x_394_);
return v___x_395_;
}
}
}
static lean_object* _init_lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_409_ = lean_unsigned_to_nat(10u);
v___x_410_ = lean_nat_to_int(v___x_409_);
return v___x_410_;
}
}
static lean_object* _init_lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_414_ = lean_unsigned_to_nat(7u);
v___x_415_ = lean_nat_to_int(v___x_414_);
return v___x_415_;
}
}
static lean_object* _init_lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__13(void){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = lean_unsigned_to_nat(11u);
v___x_420_ = lean_nat_to_int(v___x_419_);
return v___x_420_;
}
}
static lean_object* _init_lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_422_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__0));
v___x_423_ = lean_string_length(v___x_422_);
return v___x_423_;
}
}
static lean_object* _init_lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__16(void){
_start:
{
lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_424_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__15, &lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__15_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__15);
v___x_425_ = lean_nat_to_int(v___x_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg(lean_object* v_x_430_){
_start:
{
lean_object* v_inputs_431_; lean_object* v_ops_432_; lean_object* v_outputs_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; uint8_t v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; 
v_inputs_431_ = lean_ctor_get(v_x_430_, 0);
lean_inc(v_inputs_431_);
v_ops_432_ = lean_ctor_get(v_x_430_, 1);
lean_inc(v_ops_432_);
v_outputs_433_ = lean_ctor_get(v_x_430_, 2);
lean_inc(v_outputs_433_);
lean_dec_ref(v_x_430_);
v___x_434_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__5));
v___x_435_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__6));
v___x_436_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__7, &lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__7_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__7);
v___x_437_ = lp_Matmul4x4_List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0___redArg(v_inputs_431_);
v___x_438_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_438_, 0, v___x_436_);
lean_ctor_set(v___x_438_, 1, v___x_437_);
v___x_439_ = 0;
v___x_440_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_440_, 0, v___x_438_);
lean_ctor_set_uint8(v___x_440_, sizeof(void*)*1, v___x_439_);
v___x_441_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_441_, 0, v___x_435_);
lean_ctor_set(v___x_441_, 1, v___x_440_);
v___x_442_ = ((lean_object*)(lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg___closed__4));
v___x_443_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_443_, 0, v___x_441_);
lean_ctor_set(v___x_443_, 1, v___x_442_);
v___x_444_ = lean_box(1);
v___x_445_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_445_, 0, v___x_443_);
lean_ctor_set(v___x_445_, 1, v___x_444_);
v___x_446_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__9));
v___x_447_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_447_, 0, v___x_445_);
lean_ctor_set(v___x_447_, 1, v___x_446_);
v___x_448_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_448_, 0, v___x_447_);
lean_ctor_set(v___x_448_, 1, v___x_434_);
v___x_449_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__10, &lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__10_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__10);
v___x_450_ = lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg(v_ops_432_);
v___x_451_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_451_, 0, v___x_449_);
lean_ctor_set(v___x_451_, 1, v___x_450_);
v___x_452_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_452_, 0, v___x_451_);
lean_ctor_set_uint8(v___x_452_, sizeof(void*)*1, v___x_439_);
v___x_453_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_453_, 0, v___x_448_);
lean_ctor_set(v___x_453_, 1, v___x_452_);
v___x_454_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_454_, 0, v___x_453_);
lean_ctor_set(v___x_454_, 1, v___x_442_);
v___x_455_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_455_, 0, v___x_454_);
lean_ctor_set(v___x_455_, 1, v___x_444_);
v___x_456_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__12));
v___x_457_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_457_, 0, v___x_455_);
lean_ctor_set(v___x_457_, 1, v___x_456_);
v___x_458_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_458_, 0, v___x_457_);
lean_ctor_set(v___x_458_, 1, v___x_434_);
v___x_459_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__13, &lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__13_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__13);
v___x_460_ = lp_Matmul4x4_List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0___redArg(v_outputs_433_);
v___x_461_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_461_, 0, v___x_459_);
lean_ctor_set(v___x_461_, 1, v___x_460_);
v___x_462_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_462_, 0, v___x_461_);
lean_ctor_set_uint8(v___x_462_, sizeof(void*)*1, v___x_439_);
v___x_463_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_463_, 0, v___x_458_);
lean_ctor_set(v___x_463_, 1, v___x_462_);
v___x_464_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__16, &lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__16_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__16);
v___x_465_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__17));
v___x_466_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_466_, 0, v___x_465_);
lean_ctor_set(v___x_466_, 1, v___x_463_);
v___x_467_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg___closed__18));
v___x_468_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_468_, 0, v___x_466_);
lean_ctor_set(v___x_468_, 1, v___x_467_);
v___x_469_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_469_, 0, v___x_464_);
lean_ctor_set(v___x_469_, 1, v___x_468_);
v___x_470_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_470_, 0, v___x_469_);
lean_ctor_set_uint8(v___x_470_, sizeof(void*)*1, v___x_439_);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr(lean_object* v_x_471_, lean_object* v_prec_472_){
_start:
{
lean_object* v___x_473_; 
v___x_473_ = lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___redArg(v_x_471_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr___boxed(lean_object* v_x_474_, lean_object* v_prec_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = lp_Matmul4x4_Matmul4x4_Spec_instReprProgram_repr(v_x_474_, v_prec_475_);
lean_dec(v_prec_475_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0(lean_object* v_a_477_, lean_object* v_n_478_){
_start:
{
lean_object* v___x_479_; 
v___x_479_ = lp_Matmul4x4_List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0___redArg(v_a_477_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0___boxed(lean_object* v_a_480_, lean_object* v_n_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = lp_Matmul4x4_List_repr_x27___at___00Matmul4x4_Spec_instReprProgram_repr_spec__0(v_a_480_, v_n_481_);
lean_dec(v_n_481_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1(lean_object* v_a_483_, lean_object* v_n_484_){
_start:
{
lean_object* v___x_485_; 
v___x_485_ = lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___redArg(v_a_483_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1___boxed(lean_object* v_a_486_, lean_object* v_n_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = lp_Matmul4x4_List_repr___at___00Matmul4x4_Spec_instReprProgram_repr_spec__1(v_a_486_, v_n_487_);
lean_dec(v_n_487_);
return v_res_488_;
}
}
LEAN_EXPORT uint8_t lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqProgram_decEq(lean_object* v_x_491_, lean_object* v_x_492_){
_start:
{
lean_object* v_inputs_493_; lean_object* v_ops_494_; lean_object* v_outputs_495_; lean_object* v_inputs_496_; lean_object* v_ops_497_; lean_object* v_outputs_498_; lean_object* v___x_499_; uint8_t v___x_500_; 
v_inputs_493_ = lean_ctor_get(v_x_491_, 0);
lean_inc(v_inputs_493_);
v_ops_494_ = lean_ctor_get(v_x_491_, 1);
lean_inc(v_ops_494_);
v_outputs_495_ = lean_ctor_get(v_x_491_, 2);
lean_inc(v_outputs_495_);
lean_dec_ref(v_x_491_);
v_inputs_496_ = lean_ctor_get(v_x_492_, 0);
lean_inc(v_inputs_496_);
v_ops_497_ = lean_ctor_get(v_x_492_, 1);
lean_inc(v_ops_497_);
v_outputs_498_ = lean_ctor_get(v_x_492_, 2);
lean_inc(v_outputs_498_);
lean_dec_ref(v_x_492_);
v___x_499_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
lean_inc_ref(v___x_499_);
v___x_500_ = l_instDecidableEqList___redArg(v___x_499_, v_inputs_493_, v_inputs_496_);
if (v___x_500_ == 0)
{
lean_dec_ref(v___x_499_);
lean_dec(v_outputs_498_);
lean_dec(v_ops_497_);
lean_dec(v_outputs_495_);
lean_dec(v_ops_494_);
return v___x_500_;
}
else
{
lean_object* v___x_501_; uint8_t v___x_502_; 
v___x_501_ = lean_alloc_closure((void*)(lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqInst___boxed), 2, 0);
v___x_502_ = l_instDecidableEqList___redArg(v___x_501_, v_ops_494_, v_ops_497_);
if (v___x_502_ == 0)
{
lean_dec_ref(v___x_499_);
lean_dec(v_outputs_498_);
lean_dec(v_outputs_495_);
return v___x_502_;
}
else
{
uint8_t v___x_503_; 
v___x_503_ = l_instDecidableEqList___redArg(v___x_499_, v_outputs_495_, v_outputs_498_);
return v___x_503_;
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqProgram_decEq___boxed(lean_object* v_x_504_, lean_object* v_x_505_){
_start:
{
uint8_t v_res_506_; lean_object* v_r_507_; 
v_res_506_ = lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqProgram_decEq(v_x_504_, v_x_505_);
v_r_507_ = lean_box(v_res_506_);
return v_r_507_;
}
}
LEAN_EXPORT uint8_t lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqProgram(lean_object* v_x_508_, lean_object* v_x_509_){
_start:
{
uint8_t v___x_510_; 
v___x_510_ = lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqProgram_decEq(v_x_508_, v_x_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqProgram___boxed(lean_object* v_x_511_, lean_object* v_x_512_){
_start:
{
uint8_t v_res_513_; lean_object* v_r_514_; 
v_res_513_ = lp_Matmul4x4_Matmul4x4_Spec_instDecidableEqProgram(v_x_511_, v_x_512_);
v_r_514_ = lean_box(v_res_513_);
return v_r_514_;
}
}
LEAN_EXPORT uint8_t lp_Matmul4x4_Matmul4x4_Spec_monomLt(lean_object* v_x_515_, lean_object* v_x_516_){
_start:
{
if (lean_obj_tag(v_x_515_) == 0)
{
if (lean_obj_tag(v_x_516_) == 0)
{
uint8_t v___x_517_; 
v___x_517_ = 0;
return v___x_517_;
}
else
{
uint8_t v___x_518_; 
v___x_518_ = 1;
return v___x_518_;
}
}
else
{
if (lean_obj_tag(v_x_516_) == 0)
{
uint8_t v___x_519_; 
v___x_519_ = 0;
return v___x_519_;
}
else
{
lean_object* v_head_520_; lean_object* v_tail_521_; lean_object* v_head_522_; lean_object* v_tail_523_; uint8_t v___x_524_; 
v_head_520_ = lean_ctor_get(v_x_515_, 0);
v_tail_521_ = lean_ctor_get(v_x_515_, 1);
v_head_522_ = lean_ctor_get(v_x_516_, 0);
v_tail_523_ = lean_ctor_get(v_x_516_, 1);
v___x_524_ = lean_nat_dec_lt(v_head_520_, v_head_522_);
if (v___x_524_ == 0)
{
uint8_t v___x_525_; 
v___x_525_ = lean_nat_dec_lt(v_head_522_, v_head_520_);
if (v___x_525_ == 0)
{
v_x_515_ = v_tail_521_;
v_x_516_ = v_tail_523_;
goto _start;
}
else
{
return v___x_524_;
}
}
else
{
return v___x_524_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_monomLt___boxed(lean_object* v_x_527_, lean_object* v_x_528_){
_start:
{
uint8_t v_res_529_; lean_object* v_r_530_; 
v_res_529_ = lp_Matmul4x4_Matmul4x4_Spec_monomLt(v_x_527_, v_x_528_);
lean_dec(v_x_528_);
lean_dec(v_x_527_);
v_r_530_ = lean_box(v_res_529_);
return v_r_530_;
}
}
LEAN_EXPORT uint8_t lp_Matmul4x4_List_beq___at___00Matmul4x4_Spec_polyInsert_spec__0(lean_object* v_x_531_, lean_object* v_x_532_){
_start:
{
if (lean_obj_tag(v_x_531_) == 0)
{
if (lean_obj_tag(v_x_532_) == 0)
{
uint8_t v___x_533_; 
v___x_533_ = 1;
return v___x_533_;
}
else
{
uint8_t v___x_534_; 
v___x_534_ = 0;
return v___x_534_;
}
}
else
{
if (lean_obj_tag(v_x_532_) == 0)
{
uint8_t v___x_535_; 
v___x_535_ = 0;
return v___x_535_;
}
else
{
lean_object* v_head_536_; lean_object* v_tail_537_; lean_object* v_head_538_; lean_object* v_tail_539_; uint8_t v___x_540_; 
v_head_536_ = lean_ctor_get(v_x_531_, 0);
v_tail_537_ = lean_ctor_get(v_x_531_, 1);
v_head_538_ = lean_ctor_get(v_x_532_, 0);
v_tail_539_ = lean_ctor_get(v_x_532_, 1);
v___x_540_ = lean_nat_dec_eq(v_head_536_, v_head_538_);
if (v___x_540_ == 0)
{
return v___x_540_;
}
else
{
v_x_531_ = v_tail_537_;
v_x_532_ = v_tail_539_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_beq___at___00Matmul4x4_Spec_polyInsert_spec__0___boxed(lean_object* v_x_542_, lean_object* v_x_543_){
_start:
{
uint8_t v_res_544_; lean_object* v_r_545_; 
v_res_544_ = lp_Matmul4x4_List_beq___at___00Matmul4x4_Spec_polyInsert_spec__0(v_x_542_, v_x_543_);
lean_dec(v_x_543_);
lean_dec(v_x_542_);
v_r_545_ = lean_box(v_res_544_);
return v_r_545_;
}
}
static lean_object* _init_lp_Matmul4x4_Matmul4x4_Spec_polyInsert___closed__0(void){
_start:
{
lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_546_ = lean_unsigned_to_nat(0u);
v___x_547_ = lean_nat_to_int(v___x_546_);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyInsert(lean_object* v_m_548_, lean_object* v_c_549_, lean_object* v_x_550_){
_start:
{
if (lean_obj_tag(v_x_550_) == 0)
{
lean_object* v___x_551_; uint8_t v___x_552_; 
v___x_551_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_polyInsert___closed__0, &lp_Matmul4x4_Matmul4x4_Spec_polyInsert___closed__0_once, _init_lp_Matmul4x4_Matmul4x4_Spec_polyInsert___closed__0);
v___x_552_ = lean_int_dec_eq(v_c_549_, v___x_551_);
if (v___x_552_ == 0)
{
lean_object* v___x_553_; lean_object* v___x_554_; 
v___x_553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_553_, 0, v_m_548_);
lean_ctor_set(v___x_553_, 1, v_c_549_);
v___x_554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
lean_ctor_set(v___x_554_, 1, v_x_550_);
return v___x_554_;
}
else
{
lean_dec(v_c_549_);
lean_dec(v_m_548_);
return v_x_550_;
}
}
else
{
lean_object* v_head_555_; lean_object* v_tail_556_; lean_object* v_fst_557_; lean_object* v_snd_558_; uint8_t v___x_559_; 
v_head_555_ = lean_ctor_get(v_x_550_, 0);
lean_inc(v_head_555_);
v_tail_556_ = lean_ctor_get(v_x_550_, 1);
v_fst_557_ = lean_ctor_get(v_head_555_, 0);
v_snd_558_ = lean_ctor_get(v_head_555_, 1);
v___x_559_ = lp_Matmul4x4_List_beq___at___00Matmul4x4_Spec_polyInsert_spec__0(v_m_548_, v_fst_557_);
if (v___x_559_ == 0)
{
uint8_t v___x_560_; 
v___x_560_ = lp_Matmul4x4_Matmul4x4_Spec_monomLt(v_m_548_, v_fst_557_);
if (v___x_560_ == 0)
{
lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_568_; 
lean_inc(v_tail_556_);
v_isSharedCheck_568_ = !lean_is_exclusive(v_x_550_);
if (v_isSharedCheck_568_ == 0)
{
lean_object* v_unused_569_; lean_object* v_unused_570_; 
v_unused_569_ = lean_ctor_get(v_x_550_, 1);
lean_dec(v_unused_569_);
v_unused_570_ = lean_ctor_get(v_x_550_, 0);
lean_dec(v_unused_570_);
v___x_562_ = v_x_550_;
v_isShared_563_ = v_isSharedCheck_568_;
goto v_resetjp_561_;
}
else
{
lean_dec(v_x_550_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_568_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
lean_object* v___x_564_; lean_object* v___x_566_; 
v___x_564_ = lp_Matmul4x4_Matmul4x4_Spec_polyInsert(v_m_548_, v_c_549_, v_tail_556_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 1, v___x_564_);
v___x_566_ = v___x_562_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v_head_555_);
lean_ctor_set(v_reuseFailAlloc_567_, 1, v___x_564_);
v___x_566_ = v_reuseFailAlloc_567_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
return v___x_566_;
}
}
}
else
{
lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_580_; 
v_isSharedCheck_580_ = !lean_is_exclusive(v_head_555_);
if (v_isSharedCheck_580_ == 0)
{
lean_object* v_unused_581_; lean_object* v_unused_582_; 
v_unused_581_ = lean_ctor_get(v_head_555_, 1);
lean_dec(v_unused_581_);
v_unused_582_ = lean_ctor_get(v_head_555_, 0);
lean_dec(v_unused_582_);
v___x_572_ = v_head_555_;
v_isShared_573_ = v_isSharedCheck_580_;
goto v_resetjp_571_;
}
else
{
lean_dec(v_head_555_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_580_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___x_574_; uint8_t v___x_575_; 
v___x_574_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_polyInsert___closed__0, &lp_Matmul4x4_Matmul4x4_Spec_polyInsert___closed__0_once, _init_lp_Matmul4x4_Matmul4x4_Spec_polyInsert___closed__0);
v___x_575_ = lean_int_dec_eq(v_c_549_, v___x_574_);
if (v___x_575_ == 0)
{
lean_object* v___x_577_; 
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 1, v_c_549_);
lean_ctor_set(v___x_572_, 0, v_m_548_);
v___x_577_ = v___x_572_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_579_; 
v_reuseFailAlloc_579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_579_, 0, v_m_548_);
lean_ctor_set(v_reuseFailAlloc_579_, 1, v_c_549_);
v___x_577_ = v_reuseFailAlloc_579_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
lean_object* v___x_578_; 
v___x_578_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_578_, 0, v___x_577_);
lean_ctor_set(v___x_578_, 1, v_x_550_);
return v___x_578_;
}
}
else
{
lean_del_object(v___x_572_);
lean_dec(v_c_549_);
lean_dec(v_m_548_);
return v_x_550_;
}
}
}
}
else
{
lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_601_; 
lean_inc(v_snd_558_);
lean_inc(v_fst_557_);
lean_inc(v_tail_556_);
lean_dec(v_m_548_);
v_isSharedCheck_601_ = !lean_is_exclusive(v_x_550_);
if (v_isSharedCheck_601_ == 0)
{
lean_object* v_unused_602_; lean_object* v_unused_603_; 
v_unused_602_ = lean_ctor_get(v_x_550_, 1);
lean_dec(v_unused_602_);
v_unused_603_ = lean_ctor_get(v_x_550_, 0);
lean_dec(v_unused_603_);
v___x_584_ = v_x_550_;
v_isShared_585_ = v_isSharedCheck_601_;
goto v_resetjp_583_;
}
else
{
lean_dec(v_x_550_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_601_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_598_; 
v_isSharedCheck_598_ = !lean_is_exclusive(v_head_555_);
if (v_isSharedCheck_598_ == 0)
{
lean_object* v_unused_599_; lean_object* v_unused_600_; 
v_unused_599_ = lean_ctor_get(v_head_555_, 1);
lean_dec(v_unused_599_);
v_unused_600_ = lean_ctor_get(v_head_555_, 0);
lean_dec(v_unused_600_);
v___x_587_ = v_head_555_;
v_isShared_588_ = v_isSharedCheck_598_;
goto v_resetjp_586_;
}
else
{
lean_dec(v_head_555_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_598_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
lean_object* v_c_x27_x27_589_; lean_object* v___x_590_; uint8_t v___x_591_; 
v_c_x27_x27_589_ = lean_int_add(v_snd_558_, v_c_549_);
lean_dec(v_c_549_);
lean_dec(v_snd_558_);
v___x_590_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_polyInsert___closed__0, &lp_Matmul4x4_Matmul4x4_Spec_polyInsert___closed__0_once, _init_lp_Matmul4x4_Matmul4x4_Spec_polyInsert___closed__0);
v___x_591_ = lean_int_dec_eq(v_c_x27_x27_589_, v___x_590_);
if (v___x_591_ == 0)
{
lean_object* v___x_593_; 
if (v_isShared_588_ == 0)
{
lean_ctor_set(v___x_587_, 1, v_c_x27_x27_589_);
v___x_593_ = v___x_587_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v_fst_557_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v_c_x27_x27_589_);
v___x_593_ = v_reuseFailAlloc_597_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
lean_object* v___x_595_; 
if (v_isShared_585_ == 0)
{
lean_ctor_set(v___x_584_, 0, v___x_593_);
v___x_595_ = v___x_584_;
goto v_reusejp_594_;
}
else
{
lean_object* v_reuseFailAlloc_596_; 
v_reuseFailAlloc_596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_596_, 0, v___x_593_);
lean_ctor_set(v_reuseFailAlloc_596_, 1, v_tail_556_);
v___x_595_ = v_reuseFailAlloc_596_;
goto v_reusejp_594_;
}
v_reusejp_594_:
{
return v___x_595_;
}
}
}
else
{
lean_dec(v_c_x27_x27_589_);
lean_del_object(v___x_587_);
lean_del_object(v___x_584_);
lean_dec(v_fst_557_);
return v_tail_556_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyAddSign_spec__0(lean_object* v_sign_604_, lean_object* v_x_605_, lean_object* v_x_606_){
_start:
{
if (lean_obj_tag(v_x_606_) == 0)
{
return v_x_605_;
}
else
{
lean_object* v_head_607_; lean_object* v_tail_608_; lean_object* v_fst_609_; lean_object* v_snd_610_; lean_object* v___x_611_; lean_object* v___x_612_; 
v_head_607_ = lean_ctor_get(v_x_606_, 0);
lean_inc(v_head_607_);
v_tail_608_ = lean_ctor_get(v_x_606_, 1);
lean_inc(v_tail_608_);
lean_dec_ref_known(v_x_606_, 2);
v_fst_609_ = lean_ctor_get(v_head_607_, 0);
lean_inc(v_fst_609_);
v_snd_610_ = lean_ctor_get(v_head_607_, 1);
lean_inc(v_snd_610_);
lean_dec(v_head_607_);
v___x_611_ = lean_int_mul(v_sign_604_, v_snd_610_);
lean_dec(v_snd_610_);
v___x_612_ = lp_Matmul4x4_Matmul4x4_Spec_polyInsert(v_fst_609_, v___x_611_, v_x_605_);
v_x_605_ = v___x_612_;
v_x_606_ = v_tail_608_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyAddSign_spec__0___boxed(lean_object* v_sign_614_, lean_object* v_x_615_, lean_object* v_x_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyAddSign_spec__0(v_sign_614_, v_x_615_, v_x_616_);
lean_dec(v_sign_614_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyAddSign(lean_object* v_p_618_, lean_object* v_q_619_, lean_object* v_sign_620_){
_start:
{
lean_object* v___x_621_; 
v___x_621_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyAddSign_spec__0(v_sign_620_, v_p_618_, v_q_619_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyAddSign___boxed(lean_object* v_p_622_, lean_object* v_q_623_, lean_object* v_sign_624_){
_start:
{
lean_object* v_res_625_; 
v_res_625_ = lp_Matmul4x4_Matmul4x4_Spec_polyAddSign(v_p_622_, v_q_623_, v_sign_624_);
lean_dec(v_sign_624_);
return v_res_625_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyAdd(lean_object* v_p_626_, lean_object* v_q_627_){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; 
v___x_628_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4, &lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4);
v___x_629_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyAddSign_spec__0(v___x_628_, v_p_626_, v_q_627_);
return v___x_629_;
}
}
static lean_object* _init_lp_Matmul4x4_Matmul4x4_Spec_polySub___closed__0(void){
_start:
{
lean_object* v___x_630_; lean_object* v___x_631_; 
v___x_630_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4, &lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4);
v___x_631_ = lean_int_neg(v___x_630_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polySub(lean_object* v_p_632_, lean_object* v_q_633_){
_start:
{
lean_object* v___x_634_; lean_object* v___x_635_; 
v___x_634_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_polySub___closed__0, &lp_Matmul4x4_Matmul4x4_Spec_polySub___closed__0_once, _init_lp_Matmul4x4_Matmul4x4_Spec_polySub___closed__0);
v___x_635_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyAddSign_spec__0(v___x_634_, v_p_632_, v_q_633_);
return v___x_635_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_insertSorted(lean_object* v_x_636_, lean_object* v_x_637_){
_start:
{
if (lean_obj_tag(v_x_637_) == 0)
{
lean_object* v___x_638_; 
v___x_638_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_638_, 0, v_x_636_);
lean_ctor_set(v___x_638_, 1, v_x_637_);
return v___x_638_;
}
else
{
lean_object* v_head_639_; lean_object* v_tail_640_; uint8_t v___x_641_; 
v_head_639_ = lean_ctor_get(v_x_637_, 0);
v_tail_640_ = lean_ctor_get(v_x_637_, 1);
v___x_641_ = lean_nat_dec_le(v_x_636_, v_head_639_);
if (v___x_641_ == 0)
{
lean_object* v___x_643_; uint8_t v_isShared_644_; uint8_t v_isSharedCheck_649_; 
lean_inc(v_tail_640_);
lean_inc(v_head_639_);
v_isSharedCheck_649_ = !lean_is_exclusive(v_x_637_);
if (v_isSharedCheck_649_ == 0)
{
lean_object* v_unused_650_; lean_object* v_unused_651_; 
v_unused_650_ = lean_ctor_get(v_x_637_, 1);
lean_dec(v_unused_650_);
v_unused_651_ = lean_ctor_get(v_x_637_, 0);
lean_dec(v_unused_651_);
v___x_643_ = v_x_637_;
v_isShared_644_ = v_isSharedCheck_649_;
goto v_resetjp_642_;
}
else
{
lean_dec(v_x_637_);
v___x_643_ = lean_box(0);
v_isShared_644_ = v_isSharedCheck_649_;
goto v_resetjp_642_;
}
v_resetjp_642_:
{
lean_object* v___x_645_; lean_object* v___x_647_; 
v___x_645_ = lp_Matmul4x4_Matmul4x4_Spec_insertSorted(v_x_636_, v_tail_640_);
if (v_isShared_644_ == 0)
{
lean_ctor_set(v___x_643_, 1, v___x_645_);
v___x_647_ = v___x_643_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v_head_639_);
lean_ctor_set(v_reuseFailAlloc_648_, 1, v___x_645_);
v___x_647_ = v_reuseFailAlloc_648_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
return v___x_647_;
}
}
}
else
{
lean_object* v___x_652_; 
v___x_652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_652_, 0, v_x_636_);
lean_ctor_set(v___x_652_, 1, v_x_637_);
return v___x_652_;
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_monomMul(lean_object* v_x_653_, lean_object* v_x_654_){
_start:
{
if (lean_obj_tag(v_x_653_) == 0)
{
lean_inc(v_x_654_);
return v_x_654_;
}
else
{
lean_object* v_head_655_; lean_object* v_tail_656_; lean_object* v___x_657_; lean_object* v___x_658_; 
v_head_655_ = lean_ctor_get(v_x_653_, 0);
lean_inc(v_head_655_);
v_tail_656_ = lean_ctor_get(v_x_653_, 1);
lean_inc(v_tail_656_);
lean_dec_ref_known(v_x_653_, 2);
v___x_657_ = lp_Matmul4x4_Matmul4x4_Spec_monomMul(v_tail_656_, v_x_654_);
v___x_658_ = lp_Matmul4x4_Matmul4x4_Spec_insertSorted(v_head_655_, v___x_657_);
return v___x_658_;
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_monomMul___boxed(lean_object* v_x_659_, lean_object* v_x_660_){
_start:
{
lean_object* v_res_661_; 
v_res_661_ = lp_Matmul4x4_Matmul4x4_Spec_monomMul(v_x_659_, v_x_660_);
lean_dec(v_x_660_);
return v_res_661_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_maxDeg_spec__0(lean_object* v_x_662_, lean_object* v_x_663_){
_start:
{
if (lean_obj_tag(v_x_663_) == 0)
{
return v_x_662_;
}
else
{
lean_object* v_head_664_; lean_object* v_tail_665_; lean_object* v_fst_666_; lean_object* v___x_667_; uint8_t v___x_668_; 
v_head_664_ = lean_ctor_get(v_x_663_, 0);
v_tail_665_ = lean_ctor_get(v_x_663_, 1);
v_fst_666_ = lean_ctor_get(v_head_664_, 0);
v___x_667_ = l_List_lengthTR___redArg(v_fst_666_);
v___x_668_ = lean_nat_dec_le(v_x_662_, v___x_667_);
if (v___x_668_ == 0)
{
lean_dec(v___x_667_);
v_x_663_ = v_tail_665_;
goto _start;
}
else
{
lean_dec(v_x_662_);
v_x_662_ = v___x_667_;
v_x_663_ = v_tail_665_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_maxDeg_spec__0___boxed(lean_object* v_x_671_, lean_object* v_x_672_){
_start:
{
lean_object* v_res_673_; 
v_res_673_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_maxDeg_spec__0(v_x_671_, v_x_672_);
lean_dec(v_x_672_);
return v_res_673_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_maxDeg(lean_object* v_p_674_){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; 
v___x_675_ = lean_unsigned_to_nat(0u);
v___x_676_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_maxDeg_spec__0(v___x_675_, v_p_674_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_maxDeg___boxed(lean_object* v_p_677_){
_start:
{
lean_object* v_res_678_; 
v_res_678_ = lp_Matmul4x4_Matmul4x4_Spec_maxDeg(v_p_677_);
lean_dec(v_p_677_);
return v_res_678_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyMulChecked_spec__0(lean_object* v_fst_679_, lean_object* v_snd_680_, lean_object* v_x_681_, lean_object* v_x_682_){
_start:
{
if (lean_obj_tag(v_x_682_) == 0)
{
lean_dec(v_fst_679_);
return v_x_681_;
}
else
{
lean_object* v_head_683_; lean_object* v_tail_684_; lean_object* v_fst_685_; lean_object* v_snd_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; 
v_head_683_ = lean_ctor_get(v_x_682_, 0);
v_tail_684_ = lean_ctor_get(v_x_682_, 1);
v_fst_685_ = lean_ctor_get(v_head_683_, 0);
v_snd_686_ = lean_ctor_get(v_head_683_, 1);
lean_inc(v_fst_679_);
v___x_687_ = lp_Matmul4x4_Matmul4x4_Spec_monomMul(v_fst_679_, v_fst_685_);
v___x_688_ = lean_int_mul(v_snd_680_, v_snd_686_);
v___x_689_ = lp_Matmul4x4_Matmul4x4_Spec_polyInsert(v___x_687_, v___x_688_, v_x_681_);
v_x_681_ = v___x_689_;
v_x_682_ = v_tail_684_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyMulChecked_spec__0___boxed(lean_object* v_fst_691_, lean_object* v_snd_692_, lean_object* v_x_693_, lean_object* v_x_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyMulChecked_spec__0(v_fst_691_, v_snd_692_, v_x_693_, v_x_694_);
lean_dec(v_x_694_);
lean_dec(v_snd_692_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyMulChecked_spec__1(lean_object* v_q_696_, lean_object* v_x_697_, lean_object* v_x_698_){
_start:
{
if (lean_obj_tag(v_x_698_) == 0)
{
return v_x_697_;
}
else
{
lean_object* v_head_699_; lean_object* v_tail_700_; lean_object* v_fst_701_; lean_object* v_snd_702_; lean_object* v___x_703_; 
v_head_699_ = lean_ctor_get(v_x_698_, 0);
lean_inc(v_head_699_);
v_tail_700_ = lean_ctor_get(v_x_698_, 1);
lean_inc(v_tail_700_);
lean_dec_ref_known(v_x_698_, 2);
v_fst_701_ = lean_ctor_get(v_head_699_, 0);
lean_inc(v_fst_701_);
v_snd_702_ = lean_ctor_get(v_head_699_, 1);
lean_inc(v_snd_702_);
lean_dec(v_head_699_);
v___x_703_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyMulChecked_spec__0(v_fst_701_, v_snd_702_, v_x_697_, v_q_696_);
lean_dec(v_snd_702_);
v_x_697_ = v___x_703_;
v_x_698_ = v_tail_700_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyMulChecked_spec__1___boxed(lean_object* v_q_705_, lean_object* v_x_706_, lean_object* v_x_707_){
_start:
{
lean_object* v_res_708_; 
v_res_708_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyMulChecked_spec__1(v_q_705_, v_x_706_, v_x_707_);
lean_dec(v_q_705_);
return v_res_708_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyMulChecked(lean_object* v_p_711_, lean_object* v_q_712_){
_start:
{
uint8_t v___x_715_; 
v___x_715_ = l_List_isEmpty___redArg(v_p_711_);
if (v___x_715_ == 0)
{
uint8_t v___x_716_; 
v___x_716_ = l_List_isEmpty___redArg(v_q_712_);
if (v___x_716_ == 0)
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; uint8_t v___x_721_; 
v___x_717_ = lean_unsigned_to_nat(2u);
v___x_718_ = lp_Matmul4x4_Matmul4x4_Spec_maxDeg(v_p_711_);
v___x_719_ = lp_Matmul4x4_Matmul4x4_Spec_maxDeg(v_q_712_);
v___x_720_ = lean_nat_add(v___x_718_, v___x_719_);
lean_dec(v___x_719_);
lean_dec(v___x_718_);
v___x_721_ = lean_nat_dec_lt(v___x_717_, v___x_720_);
lean_dec(v___x_720_);
if (v___x_721_ == 0)
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_722_ = lean_box(0);
v___x_723_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_polyMulChecked_spec__1(v_q_712_, v___x_722_, v_p_711_);
v___x_724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
return v___x_724_;
}
else
{
lean_object* v___x_725_; 
lean_dec(v_p_711_);
v___x_725_ = lean_box(0);
return v___x_725_;
}
}
else
{
lean_dec(v_p_711_);
goto v___jp_713_;
}
}
else
{
lean_dec(v_p_711_);
goto v___jp_713_;
}
v___jp_713_:
{
lean_object* v___x_714_; 
v___x_714_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Spec_polyMulChecked___closed__0));
return v___x_714_;
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_polyMulChecked___boxed(lean_object* v_p_726_, lean_object* v_q_727_){
_start:
{
lean_object* v_res_728_; 
v_res_728_ = lp_Matmul4x4_Matmul4x4_Spec_polyMulChecked(v_p_726_, v_q_727_);
lean_dec(v_q_727_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_find_x3f___at___00Matmul4x4_Spec_memGet_spec__0(lean_object* v_a_729_, lean_object* v_x_730_){
_start:
{
if (lean_obj_tag(v_x_730_) == 0)
{
lean_object* v___x_731_; 
v___x_731_ = lean_box(0);
return v___x_731_;
}
else
{
lean_object* v_head_732_; lean_object* v_tail_733_; lean_object* v_fst_734_; uint8_t v___x_735_; 
v_head_732_ = lean_ctor_get(v_x_730_, 0);
v_tail_733_ = lean_ctor_get(v_x_730_, 1);
v_fst_734_ = lean_ctor_get(v_head_732_, 0);
v___x_735_ = lean_nat_dec_eq(v_fst_734_, v_a_729_);
if (v___x_735_ == 0)
{
v_x_730_ = v_tail_733_;
goto _start;
}
else
{
lean_object* v___x_737_; 
lean_inc(v_head_732_);
v___x_737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_737_, 0, v_head_732_);
return v___x_737_;
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_find_x3f___at___00Matmul4x4_Spec_memGet_spec__0___boxed(lean_object* v_a_738_, lean_object* v_x_739_){
_start:
{
lean_object* v_res_740_; 
v_res_740_ = lp_Matmul4x4_List_find_x3f___at___00Matmul4x4_Spec_memGet_spec__0(v_a_738_, v_x_739_);
lean_dec(v_x_739_);
lean_dec(v_a_738_);
return v_res_740_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_memGet(lean_object* v_mem_741_, lean_object* v_a_742_){
_start:
{
lean_object* v___x_743_; 
v___x_743_ = lp_Matmul4x4_List_find_x3f___at___00Matmul4x4_Spec_memGet_spec__0(v_a_742_, v_mem_741_);
if (lean_obj_tag(v___x_743_) == 0)
{
lean_object* v___x_744_; 
v___x_744_ = lean_box(0);
return v___x_744_;
}
else
{
lean_object* v_val_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_753_; 
v_val_745_ = lean_ctor_get(v___x_743_, 0);
v_isSharedCheck_753_ = !lean_is_exclusive(v___x_743_);
if (v_isSharedCheck_753_ == 0)
{
v___x_747_ = v___x_743_;
v_isShared_748_ = v_isSharedCheck_753_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_val_745_);
lean_dec(v___x_743_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_753_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v_snd_749_; lean_object* v___x_751_; 
v_snd_749_ = lean_ctor_get(v_val_745_, 1);
lean_inc(v_snd_749_);
lean_dec(v_val_745_);
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 0, v_snd_749_);
v___x_751_ = v___x_747_;
goto v_reusejp_750_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v_snd_749_);
v___x_751_ = v_reuseFailAlloc_752_;
goto v_reusejp_750_;
}
v_reusejp_750_:
{
return v___x_751_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_memGet___boxed(lean_object* v_mem_754_, lean_object* v_a_755_){
_start:
{
lean_object* v_res_756_; 
v_res_756_ = lp_Matmul4x4_Matmul4x4_Spec_memGet(v_mem_754_, v_a_755_);
lean_dec(v_a_755_);
lean_dec(v_mem_754_);
return v_res_756_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_filterTR_loop___at___00Matmul4x4_Spec_memSet_spec__0(lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_){
_start:
{
if (lean_obj_tag(v_a_758_) == 0)
{
lean_object* v___x_760_; 
v___x_760_ = l_List_reverse___redArg(v_a_759_);
return v___x_760_;
}
else
{
lean_object* v_head_761_; lean_object* v_tail_762_; lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_773_; 
v_head_761_ = lean_ctor_get(v_a_758_, 0);
v_tail_762_ = lean_ctor_get(v_a_758_, 1);
v_isSharedCheck_773_ = !lean_is_exclusive(v_a_758_);
if (v_isSharedCheck_773_ == 0)
{
v___x_764_ = v_a_758_;
v_isShared_765_ = v_isSharedCheck_773_;
goto v_resetjp_763_;
}
else
{
lean_inc(v_tail_762_);
lean_inc(v_head_761_);
lean_dec(v_a_758_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_773_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
lean_object* v_fst_766_; uint8_t v___x_767_; 
v_fst_766_ = lean_ctor_get(v_head_761_, 0);
v___x_767_ = lean_nat_dec_eq(v_fst_766_, v_a_757_);
if (v___x_767_ == 0)
{
lean_object* v___x_769_; 
if (v_isShared_765_ == 0)
{
lean_ctor_set(v___x_764_, 1, v_a_759_);
v___x_769_ = v___x_764_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_head_761_);
lean_ctor_set(v_reuseFailAlloc_771_, 1, v_a_759_);
v___x_769_ = v_reuseFailAlloc_771_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
v_a_758_ = v_tail_762_;
v_a_759_ = v___x_769_;
goto _start;
}
}
else
{
lean_del_object(v___x_764_);
lean_dec(v_head_761_);
v_a_758_ = v_tail_762_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_filterTR_loop___at___00Matmul4x4_Spec_memSet_spec__0___boxed(lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = lp_Matmul4x4_List_filterTR_loop___at___00Matmul4x4_Spec_memSet_spec__0(v_a_774_, v_a_775_, v_a_776_);
lean_dec(v_a_774_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_memSet(lean_object* v_mem_778_, lean_object* v_a_779_, lean_object* v_v_780_){
_start:
{
lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
lean_inc(v_a_779_);
v___x_781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_781_, 0, v_a_779_);
lean_ctor_set(v___x_781_, 1, v_v_780_);
v___x_782_ = lean_box(0);
v___x_783_ = lp_Matmul4x4_List_filterTR_loop___at___00Matmul4x4_Spec_memSet_spec__0(v_a_779_, v_mem_778_, v___x_782_);
lean_dec(v_a_779_);
v___x_784_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_784_, 0, v___x_781_);
lean_ctor_set(v___x_784_, 1, v___x_783_);
return v___x_784_;
}
}
LEAN_EXPORT uint8_t lp_Matmul4x4_Matmul4x4_Spec_allDistinct(lean_object* v_x_785_){
_start:
{
if (lean_obj_tag(v_x_785_) == 0)
{
uint8_t v___x_786_; 
v___x_786_ = 1;
return v___x_786_;
}
else
{
lean_object* v_head_787_; lean_object* v_tail_788_; uint8_t v___x_789_; 
v_head_787_ = lean_ctor_get(v_x_785_, 0);
v_tail_788_ = lean_ctor_get(v_x_785_, 1);
v___x_789_ = l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0(v_head_787_, v_tail_788_);
if (v___x_789_ == 0)
{
v_x_785_ = v_tail_788_;
goto _start;
}
else
{
uint8_t v___x_791_; 
v___x_791_ = 0;
return v___x_791_;
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_allDistinct___boxed(lean_object* v_x_792_){
_start:
{
uint8_t v_res_793_; lean_object* v_r_794_; 
v_res_793_ = lp_Matmul4x4_Matmul4x4_Spec_allDistinct(v_x_792_);
lean_dec(v_x_792_);
v_r_794_ = lean_box(v_res_793_);
return v_r_794_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_stepInst(lean_object* v_mem_795_, lean_object* v_cost_796_, lean_object* v_inst_797_){
_start:
{
switch(lean_obj_tag(v_inst_797_))
{
case 0:
{
lean_object* v_dst_798_; lean_object* v_src_799_; lean_object* v___x_801_; uint8_t v_isShared_802_; uint8_t v_isSharedCheck_824_; 
v_dst_798_ = lean_ctor_get(v_inst_797_, 0);
v_src_799_ = lean_ctor_get(v_inst_797_, 1);
v_isSharedCheck_824_ = !lean_is_exclusive(v_inst_797_);
if (v_isSharedCheck_824_ == 0)
{
v___x_801_ = v_inst_797_;
v_isShared_802_ = v_isSharedCheck_824_;
goto v_resetjp_800_;
}
else
{
lean_inc(v_src_799_);
lean_inc(v_dst_798_);
lean_dec(v_inst_797_);
v___x_801_ = lean_box(0);
v_isShared_802_ = v_isSharedCheck_824_;
goto v_resetjp_800_;
}
v_resetjp_800_:
{
lean_object* v___x_803_; uint8_t v___x_804_; 
v___x_803_ = lean_unsigned_to_nat(1u);
v___x_804_ = lean_nat_dec_lt(v_dst_798_, v___x_803_);
if (v___x_804_ == 0)
{
uint8_t v___x_805_; 
v___x_805_ = lean_nat_dec_lt(v_src_799_, v___x_803_);
if (v___x_805_ == 0)
{
lean_object* v___x_806_; 
v___x_806_ = lp_Matmul4x4_Matmul4x4_Spec_memGet(v_mem_795_, v_src_799_);
if (lean_obj_tag(v___x_806_) == 0)
{
lean_object* v___x_807_; 
lean_del_object(v___x_801_);
lean_dec(v_src_799_);
lean_dec(v_dst_798_);
lean_dec(v_mem_795_);
v___x_807_ = lean_box(0);
return v___x_807_;
}
else
{
lean_object* v_val_808_; lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_821_; 
v_val_808_ = lean_ctor_get(v___x_806_, 0);
v_isSharedCheck_821_ = !lean_is_exclusive(v___x_806_);
if (v_isSharedCheck_821_ == 0)
{
v___x_810_ = v___x_806_;
v_isShared_811_ = v_isSharedCheck_821_;
goto v_resetjp_809_;
}
else
{
lean_inc(v_val_808_);
lean_dec(v___x_806_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_821_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_816_; 
v___x_812_ = lp_Matmul4x4_Matmul4x4_Spec_memSet(v_mem_795_, v_dst_798_, v_val_808_);
v___x_813_ = lp_Matmul4x4_Matmul4x4_Spec_addrCost(v_src_799_);
v___x_814_ = lean_nat_add(v_cost_796_, v___x_813_);
lean_dec(v___x_813_);
if (v_isShared_802_ == 0)
{
lean_ctor_set(v___x_801_, 1, v___x_814_);
lean_ctor_set(v___x_801_, 0, v___x_812_);
v___x_816_ = v___x_801_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v___x_812_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v___x_814_);
v___x_816_ = v_reuseFailAlloc_820_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
lean_object* v___x_818_; 
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 0, v___x_816_);
v___x_818_ = v___x_810_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_819_; 
v_reuseFailAlloc_819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_819_, 0, v___x_816_);
v___x_818_ = v_reuseFailAlloc_819_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
return v___x_818_;
}
}
}
}
}
else
{
lean_object* v___x_822_; 
lean_del_object(v___x_801_);
lean_dec(v_src_799_);
lean_dec(v_dst_798_);
lean_dec(v_mem_795_);
v___x_822_ = lean_box(0);
return v___x_822_;
}
}
else
{
lean_object* v___x_823_; 
lean_del_object(v___x_801_);
lean_dec(v_src_799_);
lean_dec(v_dst_798_);
lean_dec(v_mem_795_);
v___x_823_ = lean_box(0);
return v___x_823_;
}
}
}
case 1:
{
lean_object* v_dst_825_; lean_object* v_s1_826_; lean_object* v_s2_827_; lean_object* v___x_828_; uint8_t v___x_829_; 
v_dst_825_ = lean_ctor_get(v_inst_797_, 0);
lean_inc(v_dst_825_);
v_s1_826_ = lean_ctor_get(v_inst_797_, 1);
lean_inc(v_s1_826_);
v_s2_827_ = lean_ctor_get(v_inst_797_, 2);
lean_inc(v_s2_827_);
lean_dec_ref_known(v_inst_797_, 3);
v___x_828_ = lean_unsigned_to_nat(1u);
v___x_829_ = lean_nat_dec_lt(v_dst_825_, v___x_828_);
if (v___x_829_ == 0)
{
uint8_t v___x_830_; 
v___x_830_ = lean_nat_dec_lt(v_s1_826_, v___x_828_);
if (v___x_830_ == 0)
{
uint8_t v___x_831_; 
v___x_831_ = lean_nat_dec_lt(v_s2_827_, v___x_828_);
if (v___x_831_ == 0)
{
lean_object* v___x_832_; 
v___x_832_ = lp_Matmul4x4_Matmul4x4_Spec_memGet(v_mem_795_, v_s1_826_);
if (lean_obj_tag(v___x_832_) == 1)
{
lean_object* v_val_833_; lean_object* v___x_834_; 
v_val_833_ = lean_ctor_get(v___x_832_, 0);
lean_inc(v_val_833_);
lean_dec_ref_known(v___x_832_, 1);
v___x_834_ = lp_Matmul4x4_Matmul4x4_Spec_memGet(v_mem_795_, v_s2_827_);
if (lean_obj_tag(v___x_834_) == 1)
{
lean_object* v_val_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_849_; 
v_val_835_ = lean_ctor_get(v___x_834_, 0);
v_isSharedCheck_849_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_849_ == 0)
{
v___x_837_ = v___x_834_;
v_isShared_838_ = v_isSharedCheck_849_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_val_835_);
lean_dec(v___x_834_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_849_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_847_; 
v___x_839_ = lp_Matmul4x4_Matmul4x4_Spec_polyAdd(v_val_833_, v_val_835_);
v___x_840_ = lp_Matmul4x4_Matmul4x4_Spec_memSet(v_mem_795_, v_dst_825_, v___x_839_);
v___x_841_ = lp_Matmul4x4_Matmul4x4_Spec_addrCost(v_s1_826_);
v___x_842_ = lean_nat_add(v_cost_796_, v___x_841_);
lean_dec(v___x_841_);
v___x_843_ = lp_Matmul4x4_Matmul4x4_Spec_addrCost(v_s2_827_);
v___x_844_ = lean_nat_add(v___x_842_, v___x_843_);
lean_dec(v___x_843_);
lean_dec(v___x_842_);
v___x_845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_845_, 0, v___x_840_);
lean_ctor_set(v___x_845_, 1, v___x_844_);
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 0, v___x_845_);
v___x_847_ = v___x_837_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v___x_845_);
v___x_847_ = v_reuseFailAlloc_848_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
return v___x_847_;
}
}
}
else
{
lean_object* v___x_850_; 
lean_dec(v___x_834_);
lean_dec(v_val_833_);
lean_dec(v_s2_827_);
lean_dec(v_s1_826_);
lean_dec(v_dst_825_);
lean_dec(v_mem_795_);
v___x_850_ = lean_box(0);
return v___x_850_;
}
}
else
{
lean_object* v___x_851_; 
lean_dec(v___x_832_);
lean_dec(v_s2_827_);
lean_dec(v_s1_826_);
lean_dec(v_dst_825_);
lean_dec(v_mem_795_);
v___x_851_ = lean_box(0);
return v___x_851_;
}
}
else
{
lean_object* v___x_852_; 
lean_dec(v_s2_827_);
lean_dec(v_s1_826_);
lean_dec(v_dst_825_);
lean_dec(v_mem_795_);
v___x_852_ = lean_box(0);
return v___x_852_;
}
}
else
{
lean_object* v___x_853_; 
lean_dec(v_s2_827_);
lean_dec(v_s1_826_);
lean_dec(v_dst_825_);
lean_dec(v_mem_795_);
v___x_853_ = lean_box(0);
return v___x_853_;
}
}
else
{
lean_object* v___x_854_; 
lean_dec(v_s2_827_);
lean_dec(v_s1_826_);
lean_dec(v_dst_825_);
lean_dec(v_mem_795_);
v___x_854_ = lean_box(0);
return v___x_854_;
}
}
case 2:
{
lean_object* v_dst_855_; lean_object* v_s1_856_; lean_object* v_s2_857_; lean_object* v___x_858_; uint8_t v___x_859_; 
v_dst_855_ = lean_ctor_get(v_inst_797_, 0);
lean_inc(v_dst_855_);
v_s1_856_ = lean_ctor_get(v_inst_797_, 1);
lean_inc(v_s1_856_);
v_s2_857_ = lean_ctor_get(v_inst_797_, 2);
lean_inc(v_s2_857_);
lean_dec_ref_known(v_inst_797_, 3);
v___x_858_ = lean_unsigned_to_nat(1u);
v___x_859_ = lean_nat_dec_lt(v_dst_855_, v___x_858_);
if (v___x_859_ == 0)
{
uint8_t v___x_860_; 
v___x_860_ = lean_nat_dec_lt(v_s1_856_, v___x_858_);
if (v___x_860_ == 0)
{
uint8_t v___x_861_; 
v___x_861_ = lean_nat_dec_lt(v_s2_857_, v___x_858_);
if (v___x_861_ == 0)
{
lean_object* v___x_862_; 
v___x_862_ = lp_Matmul4x4_Matmul4x4_Spec_memGet(v_mem_795_, v_s1_856_);
if (lean_obj_tag(v___x_862_) == 1)
{
lean_object* v_val_863_; lean_object* v___x_864_; 
v_val_863_ = lean_ctor_get(v___x_862_, 0);
lean_inc(v_val_863_);
lean_dec_ref_known(v___x_862_, 1);
v___x_864_ = lp_Matmul4x4_Matmul4x4_Spec_memGet(v_mem_795_, v_s2_857_);
if (lean_obj_tag(v___x_864_) == 1)
{
lean_object* v_val_865_; lean_object* v___x_867_; uint8_t v_isShared_868_; uint8_t v_isSharedCheck_879_; 
v_val_865_ = lean_ctor_get(v___x_864_, 0);
v_isSharedCheck_879_ = !lean_is_exclusive(v___x_864_);
if (v_isSharedCheck_879_ == 0)
{
v___x_867_ = v___x_864_;
v_isShared_868_ = v_isSharedCheck_879_;
goto v_resetjp_866_;
}
else
{
lean_inc(v_val_865_);
lean_dec(v___x_864_);
v___x_867_ = lean_box(0);
v_isShared_868_ = v_isSharedCheck_879_;
goto v_resetjp_866_;
}
v_resetjp_866_:
{
lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_877_; 
v___x_869_ = lp_Matmul4x4_Matmul4x4_Spec_polySub(v_val_863_, v_val_865_);
v___x_870_ = lp_Matmul4x4_Matmul4x4_Spec_memSet(v_mem_795_, v_dst_855_, v___x_869_);
v___x_871_ = lp_Matmul4x4_Matmul4x4_Spec_addrCost(v_s1_856_);
v___x_872_ = lean_nat_add(v_cost_796_, v___x_871_);
lean_dec(v___x_871_);
v___x_873_ = lp_Matmul4x4_Matmul4x4_Spec_addrCost(v_s2_857_);
v___x_874_ = lean_nat_add(v___x_872_, v___x_873_);
lean_dec(v___x_873_);
lean_dec(v___x_872_);
v___x_875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_875_, 0, v___x_870_);
lean_ctor_set(v___x_875_, 1, v___x_874_);
if (v_isShared_868_ == 0)
{
lean_ctor_set(v___x_867_, 0, v___x_875_);
v___x_877_ = v___x_867_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___x_875_);
v___x_877_ = v_reuseFailAlloc_878_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
return v___x_877_;
}
}
}
else
{
lean_object* v___x_880_; 
lean_dec(v___x_864_);
lean_dec(v_val_863_);
lean_dec(v_s2_857_);
lean_dec(v_s1_856_);
lean_dec(v_dst_855_);
lean_dec(v_mem_795_);
v___x_880_ = lean_box(0);
return v___x_880_;
}
}
else
{
lean_object* v___x_881_; 
lean_dec(v___x_862_);
lean_dec(v_s2_857_);
lean_dec(v_s1_856_);
lean_dec(v_dst_855_);
lean_dec(v_mem_795_);
v___x_881_ = lean_box(0);
return v___x_881_;
}
}
else
{
lean_object* v___x_882_; 
lean_dec(v_s2_857_);
lean_dec(v_s1_856_);
lean_dec(v_dst_855_);
lean_dec(v_mem_795_);
v___x_882_ = lean_box(0);
return v___x_882_;
}
}
else
{
lean_object* v___x_883_; 
lean_dec(v_s2_857_);
lean_dec(v_s1_856_);
lean_dec(v_dst_855_);
lean_dec(v_mem_795_);
v___x_883_ = lean_box(0);
return v___x_883_;
}
}
else
{
lean_object* v___x_884_; 
lean_dec(v_s2_857_);
lean_dec(v_s1_856_);
lean_dec(v_dst_855_);
lean_dec(v_mem_795_);
v___x_884_ = lean_box(0);
return v___x_884_;
}
}
default: 
{
lean_object* v_dst_885_; lean_object* v_s1_886_; lean_object* v_s2_887_; lean_object* v___x_888_; uint8_t v___x_889_; 
v_dst_885_ = lean_ctor_get(v_inst_797_, 0);
lean_inc(v_dst_885_);
v_s1_886_ = lean_ctor_get(v_inst_797_, 1);
lean_inc(v_s1_886_);
v_s2_887_ = lean_ctor_get(v_inst_797_, 2);
lean_inc(v_s2_887_);
lean_dec_ref_known(v_inst_797_, 3);
v___x_888_ = lean_unsigned_to_nat(1u);
v___x_889_ = lean_nat_dec_lt(v_dst_885_, v___x_888_);
if (v___x_889_ == 0)
{
uint8_t v___x_890_; 
v___x_890_ = lean_nat_dec_lt(v_s1_886_, v___x_888_);
if (v___x_890_ == 0)
{
uint8_t v___x_891_; 
v___x_891_ = lean_nat_dec_lt(v_s2_887_, v___x_888_);
if (v___x_891_ == 0)
{
lean_object* v___x_892_; 
v___x_892_ = lp_Matmul4x4_Matmul4x4_Spec_memGet(v_mem_795_, v_s1_886_);
if (lean_obj_tag(v___x_892_) == 1)
{
lean_object* v_val_893_; lean_object* v___x_894_; 
v_val_893_ = lean_ctor_get(v___x_892_, 0);
lean_inc(v_val_893_);
lean_dec_ref_known(v___x_892_, 1);
v___x_894_ = lp_Matmul4x4_Matmul4x4_Spec_memGet(v_mem_795_, v_s2_887_);
if (lean_obj_tag(v___x_894_) == 1)
{
lean_object* v_val_895_; lean_object* v___x_896_; 
v_val_895_ = lean_ctor_get(v___x_894_, 0);
lean_inc(v_val_895_);
lean_dec_ref_known(v___x_894_, 1);
v___x_896_ = lp_Matmul4x4_Matmul4x4_Spec_polyMulChecked(v_val_893_, v_val_895_);
lean_dec(v_val_895_);
if (lean_obj_tag(v___x_896_) == 0)
{
lean_object* v___x_897_; 
lean_dec(v_s2_887_);
lean_dec(v_s1_886_);
lean_dec(v_dst_885_);
lean_dec(v_mem_795_);
v___x_897_ = lean_box(0);
return v___x_897_;
}
else
{
lean_object* v_val_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_911_; 
v_val_898_ = lean_ctor_get(v___x_896_, 0);
v_isSharedCheck_911_ = !lean_is_exclusive(v___x_896_);
if (v_isSharedCheck_911_ == 0)
{
v___x_900_ = v___x_896_;
v_isShared_901_ = v_isSharedCheck_911_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_val_898_);
lean_dec(v___x_896_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_911_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_909_; 
v___x_902_ = lp_Matmul4x4_Matmul4x4_Spec_memSet(v_mem_795_, v_dst_885_, v_val_898_);
v___x_903_ = lp_Matmul4x4_Matmul4x4_Spec_addrCost(v_s1_886_);
v___x_904_ = lean_nat_add(v_cost_796_, v___x_903_);
lean_dec(v___x_903_);
v___x_905_ = lp_Matmul4x4_Matmul4x4_Spec_addrCost(v_s2_887_);
v___x_906_ = lean_nat_add(v___x_904_, v___x_905_);
lean_dec(v___x_905_);
lean_dec(v___x_904_);
v___x_907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_902_);
lean_ctor_set(v___x_907_, 1, v___x_906_);
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 0, v___x_907_);
v___x_909_ = v___x_900_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v___x_907_);
v___x_909_ = v_reuseFailAlloc_910_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
return v___x_909_;
}
}
}
}
else
{
lean_object* v___x_912_; 
lean_dec(v___x_894_);
lean_dec(v_val_893_);
lean_dec(v_s2_887_);
lean_dec(v_s1_886_);
lean_dec(v_dst_885_);
lean_dec(v_mem_795_);
v___x_912_ = lean_box(0);
return v___x_912_;
}
}
else
{
lean_object* v___x_913_; 
lean_dec(v___x_892_);
lean_dec(v_s2_887_);
lean_dec(v_s1_886_);
lean_dec(v_dst_885_);
lean_dec(v_mem_795_);
v___x_913_ = lean_box(0);
return v___x_913_;
}
}
else
{
lean_object* v___x_914_; 
lean_dec(v_s2_887_);
lean_dec(v_s1_886_);
lean_dec(v_dst_885_);
lean_dec(v_mem_795_);
v___x_914_ = lean_box(0);
return v___x_914_;
}
}
else
{
lean_object* v___x_915_; 
lean_dec(v_s2_887_);
lean_dec(v_s1_886_);
lean_dec(v_dst_885_);
lean_dec(v_mem_795_);
v___x_915_ = lean_box(0);
return v___x_915_;
}
}
else
{
lean_object* v___x_916_; 
lean_dec(v_s2_887_);
lean_dec(v_s1_886_);
lean_dec(v_dst_885_);
lean_dec(v_mem_795_);
v___x_916_ = lean_box(0);
return v___x_916_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_stepInst___boxed(lean_object* v_mem_917_, lean_object* v_cost_918_, lean_object* v_inst_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = lp_Matmul4x4_Matmul4x4_Spec_stepInst(v_mem_917_, v_cost_918_, v_inst_919_);
lean_dec(v_cost_918_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_runOps(lean_object* v_mem_921_, lean_object* v_cost_922_, lean_object* v_x_923_){
_start:
{
if (lean_obj_tag(v_x_923_) == 0)
{
lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_924_, 0, v_mem_921_);
lean_ctor_set(v___x_924_, 1, v_cost_922_);
v___x_925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_925_, 0, v___x_924_);
return v___x_925_;
}
else
{
lean_object* v_head_926_; lean_object* v_tail_927_; lean_object* v___x_928_; 
v_head_926_ = lean_ctor_get(v_x_923_, 0);
lean_inc(v_head_926_);
v_tail_927_ = lean_ctor_get(v_x_923_, 1);
lean_inc(v_tail_927_);
lean_dec_ref_known(v_x_923_, 2);
v___x_928_ = lp_Matmul4x4_Matmul4x4_Spec_stepInst(v_mem_921_, v_cost_922_, v_head_926_);
lean_dec(v_cost_922_);
if (lean_obj_tag(v___x_928_) == 0)
{
lean_dec(v_tail_927_);
return v___x_928_;
}
else
{
lean_object* v_val_929_; lean_object* v_fst_930_; lean_object* v_snd_931_; 
v_val_929_ = lean_ctor_get(v___x_928_, 0);
lean_inc(v_val_929_);
lean_dec_ref_known(v___x_928_, 1);
v_fst_930_ = lean_ctor_get(v_val_929_, 0);
lean_inc(v_fst_930_);
v_snd_931_ = lean_ctor_get(v_val_929_, 1);
lean_inc(v_snd_931_);
lean_dec(v_val_929_);
v_mem_921_ = v_fst_930_;
v_cost_922_ = v_snd_931_;
v_x_923_ = v_tail_927_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_collectOutputs(lean_object* v_mem_933_, lean_object* v_cost_934_, lean_object* v_x_935_){
_start:
{
if (lean_obj_tag(v_x_935_) == 0)
{
lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_936_ = lean_box(0);
v___x_937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_937_, 0, v___x_936_);
lean_ctor_set(v___x_937_, 1, v_cost_934_);
v___x_938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_938_, 0, v___x_937_);
return v___x_938_;
}
else
{
lean_object* v_head_939_; lean_object* v_tail_940_; lean_object* v___x_942_; uint8_t v_isShared_943_; uint8_t v_isSharedCheck_974_; 
v_head_939_ = lean_ctor_get(v_x_935_, 0);
v_tail_940_ = lean_ctor_get(v_x_935_, 1);
v_isSharedCheck_974_ = !lean_is_exclusive(v_x_935_);
if (v_isSharedCheck_974_ == 0)
{
v___x_942_ = v_x_935_;
v_isShared_943_ = v_isSharedCheck_974_;
goto v_resetjp_941_;
}
else
{
lean_inc(v_tail_940_);
lean_inc(v_head_939_);
lean_dec(v_x_935_);
v___x_942_ = lean_box(0);
v_isShared_943_ = v_isSharedCheck_974_;
goto v_resetjp_941_;
}
v_resetjp_941_:
{
lean_object* v___x_944_; uint8_t v___x_945_; 
v___x_944_ = lean_unsigned_to_nat(1u);
v___x_945_ = lean_nat_dec_lt(v_head_939_, v___x_944_);
if (v___x_945_ == 0)
{
lean_object* v___x_946_; 
v___x_946_ = lp_Matmul4x4_Matmul4x4_Spec_memGet(v_mem_933_, v_head_939_);
if (lean_obj_tag(v___x_946_) == 1)
{
lean_object* v_val_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; 
v_val_947_ = lean_ctor_get(v___x_946_, 0);
lean_inc(v_val_947_);
lean_dec_ref_known(v___x_946_, 1);
v___x_948_ = lp_Matmul4x4_Matmul4x4_Spec_addrCost(v_head_939_);
v___x_949_ = lean_nat_add(v_cost_934_, v___x_948_);
lean_dec(v___x_948_);
lean_dec(v_cost_934_);
v___x_950_ = lp_Matmul4x4_Matmul4x4_Spec_collectOutputs(v_mem_933_, v___x_949_, v_tail_940_);
if (lean_obj_tag(v___x_950_) == 1)
{
lean_object* v_val_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_970_; 
v_val_951_ = lean_ctor_get(v___x_950_, 0);
v_isSharedCheck_970_ = !lean_is_exclusive(v___x_950_);
if (v_isSharedCheck_970_ == 0)
{
v___x_953_ = v___x_950_;
v_isShared_954_ = v_isSharedCheck_970_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_val_951_);
lean_dec(v___x_950_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_970_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v_fst_955_; lean_object* v_snd_956_; lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_969_; 
v_fst_955_ = lean_ctor_get(v_val_951_, 0);
v_snd_956_ = lean_ctor_get(v_val_951_, 1);
v_isSharedCheck_969_ = !lean_is_exclusive(v_val_951_);
if (v_isSharedCheck_969_ == 0)
{
v___x_958_ = v_val_951_;
v_isShared_959_ = v_isSharedCheck_969_;
goto v_resetjp_957_;
}
else
{
lean_inc(v_snd_956_);
lean_inc(v_fst_955_);
lean_dec(v_val_951_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_969_;
goto v_resetjp_957_;
}
v_resetjp_957_:
{
lean_object* v___x_961_; 
if (v_isShared_943_ == 0)
{
lean_ctor_set(v___x_942_, 1, v_fst_955_);
lean_ctor_set(v___x_942_, 0, v_val_947_);
v___x_961_ = v___x_942_;
goto v_reusejp_960_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_val_947_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v_fst_955_);
v___x_961_ = v_reuseFailAlloc_968_;
goto v_reusejp_960_;
}
v_reusejp_960_:
{
lean_object* v___x_963_; 
if (v_isShared_959_ == 0)
{
lean_ctor_set(v___x_958_, 0, v___x_961_);
v___x_963_ = v___x_958_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v___x_961_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v_snd_956_);
v___x_963_ = v_reuseFailAlloc_967_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
lean_object* v___x_965_; 
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 0, v___x_963_);
v___x_965_ = v___x_953_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v___x_963_);
v___x_965_ = v_reuseFailAlloc_966_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
return v___x_965_;
}
}
}
}
}
}
else
{
lean_object* v___x_971_; 
lean_dec(v___x_950_);
lean_dec(v_val_947_);
lean_del_object(v___x_942_);
v___x_971_ = lean_box(0);
return v___x_971_;
}
}
else
{
lean_object* v___x_972_; 
lean_dec(v___x_946_);
lean_del_object(v___x_942_);
lean_dec(v_tail_940_);
lean_dec(v_head_939_);
lean_dec(v_cost_934_);
v___x_972_ = lean_box(0);
return v___x_972_;
}
}
else
{
lean_object* v___x_973_; 
lean_del_object(v___x_942_);
lean_dec(v_tail_940_);
lean_dec(v_head_939_);
lean_dec(v_cost_934_);
v___x_973_ = lean_box(0);
return v___x_973_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_collectOutputs___boxed(lean_object* v_mem_975_, lean_object* v_cost_976_, lean_object* v_x_977_){
_start:
{
lean_object* v_res_978_; 
v_res_978_ = lp_Matmul4x4_Matmul4x4_Spec_collectOutputs(v_mem_975_, v_cost_976_, v_x_977_);
lean_dec(v_mem_975_);
return v_res_978_;
}
}
LEAN_EXPORT uint8_t lp_Matmul4x4_List_all___at___00Matmul4x4_Spec_simulate_spec__0(lean_object* v_x_979_){
_start:
{
if (lean_obj_tag(v_x_979_) == 0)
{
uint8_t v___x_980_; 
v___x_980_ = 1;
return v___x_980_;
}
else
{
lean_object* v_head_981_; lean_object* v_tail_982_; lean_object* v___x_983_; uint8_t v___x_984_; 
v_head_981_ = lean_ctor_get(v_x_979_, 0);
v_tail_982_ = lean_ctor_get(v_x_979_, 1);
v___x_983_ = lean_unsigned_to_nat(1u);
v___x_984_ = lean_nat_dec_le(v___x_983_, v_head_981_);
if (v___x_984_ == 0)
{
return v___x_984_;
}
else
{
v_x_979_ = v_tail_982_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_all___at___00Matmul4x4_Spec_simulate_spec__0___boxed(lean_object* v_x_986_){
_start:
{
uint8_t v_res_987_; lean_object* v_r_988_; 
v_res_987_ = lp_Matmul4x4_List_all___at___00Matmul4x4_Spec_simulate_spec__0(v_x_986_);
lean_dec(v_x_986_);
v_r_988_ = lean_box(v_res_987_);
return v_r_988_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_simulate(lean_object* v_p_989_, lean_object* v_inPolys_990_){
_start:
{
lean_object* v_inputs_991_; lean_object* v_ops_992_; lean_object* v_outputs_993_; lean_object* v___x_994_; lean_object* v___x_995_; uint8_t v___x_996_; 
v_inputs_991_ = lean_ctor_get(v_p_989_, 0);
lean_inc(v_inputs_991_);
v_ops_992_ = lean_ctor_get(v_p_989_, 1);
lean_inc(v_ops_992_);
v_outputs_993_ = lean_ctor_get(v_p_989_, 2);
lean_inc(v_outputs_993_);
lean_dec_ref(v_p_989_);
v___x_994_ = l_List_lengthTR___redArg(v_inputs_991_);
v___x_995_ = l_List_lengthTR___redArg(v_inPolys_990_);
v___x_996_ = lean_nat_dec_eq(v___x_994_, v___x_995_);
lean_dec(v___x_995_);
lean_dec(v___x_994_);
if (v___x_996_ == 0)
{
lean_object* v___x_997_; 
lean_dec(v_outputs_993_);
lean_dec(v_ops_992_);
lean_dec(v_inputs_991_);
lean_dec(v_inPolys_990_);
v___x_997_ = lean_box(0);
return v___x_997_;
}
else
{
uint8_t v___x_998_; 
v___x_998_ = lp_Matmul4x4_List_all___at___00Matmul4x4_Spec_simulate_spec__0(v_inputs_991_);
if (v___x_998_ == 0)
{
lean_object* v___x_999_; 
lean_dec(v_outputs_993_);
lean_dec(v_ops_992_);
lean_dec(v_inputs_991_);
lean_dec(v_inPolys_990_);
v___x_999_ = lean_box(0);
return v___x_999_;
}
else
{
uint8_t v___x_1000_; 
v___x_1000_ = lp_Matmul4x4_Matmul4x4_Spec_allDistinct(v_inputs_991_);
if (v___x_1000_ == 0)
{
lean_object* v___x_1001_; 
lean_dec(v_outputs_993_);
lean_dec(v_ops_992_);
lean_dec(v_inputs_991_);
lean_dec(v_inPolys_990_);
v___x_1001_ = lean_box(0);
return v___x_1001_;
}
else
{
lean_object* v_initMem_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; 
v_initMem_1002_ = l_List_zipWith___at___00List_zip_spec__0___redArg(v_inputs_991_, v_inPolys_990_);
v___x_1003_ = lean_unsigned_to_nat(0u);
v___x_1004_ = lp_Matmul4x4_Matmul4x4_Spec_runOps(v_initMem_1002_, v___x_1003_, v_ops_992_);
if (lean_obj_tag(v___x_1004_) == 0)
{
lean_object* v___x_1005_; 
lean_dec(v_outputs_993_);
v___x_1005_ = lean_box(0);
return v___x_1005_;
}
else
{
lean_object* v_val_1006_; lean_object* v_fst_1007_; lean_object* v_snd_1008_; lean_object* v___x_1009_; 
v_val_1006_ = lean_ctor_get(v___x_1004_, 0);
lean_inc(v_val_1006_);
lean_dec_ref_known(v___x_1004_, 1);
v_fst_1007_ = lean_ctor_get(v_val_1006_, 0);
lean_inc(v_fst_1007_);
v_snd_1008_ = lean_ctor_get(v_val_1006_, 1);
lean_inc(v_snd_1008_);
lean_dec(v_val_1006_);
v___x_1009_ = lp_Matmul4x4_Matmul4x4_Spec_collectOutputs(v_fst_1007_, v_snd_1008_, v_outputs_993_);
lean_dec(v_fst_1007_);
return v___x_1009_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_mapTR_loop___at___00Matmul4x4_Spec_symbolicInputs_spec__0(lean_object* v_a_1010_, lean_object* v_a_1011_){
_start:
{
if (lean_obj_tag(v_a_1010_) == 0)
{
lean_object* v___x_1012_; 
v___x_1012_ = l_List_reverse___redArg(v_a_1011_);
return v___x_1012_;
}
else
{
lean_object* v_head_1013_; lean_object* v_tail_1014_; lean_object* v___x_1016_; uint8_t v_isShared_1017_; uint8_t v_isSharedCheck_1027_; 
v_head_1013_ = lean_ctor_get(v_a_1010_, 0);
v_tail_1014_ = lean_ctor_get(v_a_1010_, 1);
v_isSharedCheck_1027_ = !lean_is_exclusive(v_a_1010_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_1016_ = v_a_1010_;
v_isShared_1017_ = v_isSharedCheck_1027_;
goto v_resetjp_1015_;
}
else
{
lean_inc(v_tail_1014_);
lean_inc(v_head_1013_);
lean_dec(v_a_1010_);
v___x_1016_ = lean_box(0);
v_isShared_1017_ = v_isSharedCheck_1027_;
goto v_resetjp_1015_;
}
v_resetjp_1015_:
{
lean_object* v___x_1018_; lean_object* v___x_1020_; 
v___x_1018_ = lean_box(0);
if (v_isShared_1017_ == 0)
{
lean_ctor_set(v___x_1016_, 1, v___x_1018_);
v___x_1020_ = v___x_1016_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v_head_1013_);
lean_ctor_set(v_reuseFailAlloc_1026_, 1, v___x_1018_);
v___x_1020_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
v___x_1021_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4, &lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4);
v___x_1022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1022_, 0, v___x_1020_);
lean_ctor_set(v___x_1022_, 1, v___x_1021_);
v___x_1023_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1022_);
lean_ctor_set(v___x_1023_, 1, v___x_1018_);
v___x_1024_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
lean_ctor_set(v___x_1024_, 1, v_a_1011_);
v_a_1010_ = v_tail_1014_;
v_a_1011_ = v___x_1024_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_symbolicInputs(lean_object* v_n_1028_){
_start:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1029_ = lean_unsigned_to_nat(2u);
v___x_1030_ = lean_nat_mul(v___x_1029_, v_n_1028_);
v___x_1031_ = lean_nat_mul(v___x_1030_, v_n_1028_);
lean_dec(v___x_1030_);
v___x_1032_ = l_List_range(v___x_1031_);
v___x_1033_ = lean_box(0);
v___x_1034_ = lp_Matmul4x4_List_mapTR_loop___at___00Matmul4x4_Spec_symbolicInputs_spec__0(v___x_1032_, v___x_1033_);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_symbolicInputs___boxed(lean_object* v_n_1035_){
_start:
{
lean_object* v_res_1036_; 
v_res_1036_ = lp_Matmul4x4_Matmul4x4_Spec_symbolicInputs(v_n_1035_);
lean_dec(v_n_1035_);
return v_res_1036_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__0(lean_object* v_i_1037_, lean_object* v_n_1038_, lean_object* v_j_1039_, lean_object* v_x_1040_, lean_object* v_x_1041_){
_start:
{
if (lean_obj_tag(v_x_1041_) == 0)
{
return v_x_1040_;
}
else
{
lean_object* v_head_1042_; lean_object* v_tail_1043_; lean_object* v___x_1045_; uint8_t v_isShared_1046_; uint8_t v_isSharedCheck_1061_; 
v_head_1042_ = lean_ctor_get(v_x_1041_, 0);
v_tail_1043_ = lean_ctor_get(v_x_1041_, 1);
v_isSharedCheck_1061_ = !lean_is_exclusive(v_x_1041_);
if (v_isSharedCheck_1061_ == 0)
{
v___x_1045_ = v_x_1041_;
v_isShared_1046_ = v_isSharedCheck_1061_;
goto v_resetjp_1044_;
}
else
{
lean_inc(v_tail_1043_);
lean_inc(v_head_1042_);
lean_dec(v_x_1041_);
v___x_1045_ = lean_box(0);
v_isShared_1046_ = v_isSharedCheck_1061_;
goto v_resetjp_1044_;
}
v_resetjp_1044_:
{
lean_object* v___x_1047_; lean_object* v_u_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v_v_1052_; lean_object* v___x_1053_; lean_object* v___x_1055_; 
v___x_1047_ = lean_nat_mul(v_i_1037_, v_n_1038_);
v_u_1048_ = lean_nat_add(v___x_1047_, v_head_1042_);
lean_dec(v___x_1047_);
v___x_1049_ = lean_nat_mul(v_n_1038_, v_n_1038_);
v___x_1050_ = lean_nat_mul(v_head_1042_, v_n_1038_);
lean_dec(v_head_1042_);
v___x_1051_ = lean_nat_add(v___x_1049_, v___x_1050_);
lean_dec(v___x_1050_);
lean_dec(v___x_1049_);
v_v_1052_ = lean_nat_add(v___x_1051_, v_j_1039_);
lean_dec(v___x_1051_);
v___x_1053_ = lean_box(0);
if (v_isShared_1046_ == 0)
{
lean_ctor_set(v___x_1045_, 1, v___x_1053_);
lean_ctor_set(v___x_1045_, 0, v_v_1052_);
v___x_1055_ = v___x_1045_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v___x_1053_);
v___x_1055_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1056_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1056_, 0, v_u_1048_);
lean_ctor_set(v___x_1056_, 1, v___x_1055_);
v___x_1057_ = lean_obj_once(&lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4, &lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4_once, _init_lp_Matmul4x4_Matmul4x4_Spec_instReprInst_repr___closed__4);
v___x_1058_ = lp_Matmul4x4_Matmul4x4_Spec_polyInsert(v___x_1056_, v___x_1057_, v_x_1040_);
v_x_1040_ = v___x_1058_;
v_x_1041_ = v_tail_1043_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__0___boxed(lean_object* v_i_1062_, lean_object* v_n_1063_, lean_object* v_j_1064_, lean_object* v_x_1065_, lean_object* v_x_1066_){
_start:
{
lean_object* v_res_1067_; 
v_res_1067_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__0(v_i_1062_, v_n_1063_, v_j_1064_, v_x_1065_, v_x_1066_);
lean_dec(v_j_1064_);
lean_dec(v_n_1063_);
lean_dec(v_i_1062_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_mapTR_loop___at___00List_mapTR_loop___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__1_spec__1(lean_object* v_n_1068_, lean_object* v_i_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_){
_start:
{
if (lean_obj_tag(v_a_1070_) == 0)
{
lean_object* v___x_1072_; 
lean_dec(v_n_1068_);
v___x_1072_ = l_List_reverse___redArg(v_a_1071_);
return v___x_1072_;
}
else
{
lean_object* v_head_1073_; lean_object* v_tail_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1085_; 
v_head_1073_ = lean_ctor_get(v_a_1070_, 0);
v_tail_1074_ = lean_ctor_get(v_a_1070_, 1);
v_isSharedCheck_1085_ = !lean_is_exclusive(v_a_1070_);
if (v_isSharedCheck_1085_ == 0)
{
v___x_1076_ = v_a_1070_;
v_isShared_1077_ = v_isSharedCheck_1085_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_tail_1074_);
lean_inc(v_head_1073_);
lean_dec(v_a_1070_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1085_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1082_; 
v___x_1078_ = lean_box(0);
lean_inc(v_n_1068_);
v___x_1079_ = l_List_range(v_n_1068_);
v___x_1080_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__0(v_i_1069_, v_n_1068_, v_head_1073_, v___x_1078_, v___x_1079_);
lean_dec(v_head_1073_);
if (v_isShared_1077_ == 0)
{
lean_ctor_set(v___x_1076_, 1, v_a_1071_);
lean_ctor_set(v___x_1076_, 0, v___x_1080_);
v___x_1082_ = v___x_1076_;
goto v_reusejp_1081_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v___x_1080_);
lean_ctor_set(v_reuseFailAlloc_1084_, 1, v_a_1071_);
v___x_1082_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1081_;
}
v_reusejp_1081_:
{
v_a_1070_ = v_tail_1074_;
v_a_1071_ = v___x_1082_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_mapTR_loop___at___00List_mapTR_loop___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__1_spec__1___boxed(lean_object* v_n_1086_, lean_object* v_i_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
lean_object* v_res_1090_; 
v_res_1090_ = lp_Matmul4x4_List_mapTR_loop___at___00List_mapTR_loop___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__1_spec__1(v_n_1086_, v_i_1087_, v_a_1088_, v_a_1089_);
lean_dec(v_i_1087_);
return v_res_1090_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_mapTR_loop___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__1(lean_object* v_i_1091_, lean_object* v_n_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_){
_start:
{
if (lean_obj_tag(v_a_1093_) == 0)
{
lean_object* v___x_1095_; 
lean_dec(v_n_1092_);
v___x_1095_ = l_List_reverse___redArg(v_a_1094_);
return v___x_1095_;
}
else
{
lean_object* v_head_1096_; lean_object* v_tail_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1108_; 
v_head_1096_ = lean_ctor_get(v_a_1093_, 0);
v_tail_1097_ = lean_ctor_get(v_a_1093_, 1);
v_isSharedCheck_1108_ = !lean_is_exclusive(v_a_1093_);
if (v_isSharedCheck_1108_ == 0)
{
v___x_1099_ = v_a_1093_;
v_isShared_1100_ = v_isSharedCheck_1108_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_tail_1097_);
lean_inc(v_head_1096_);
lean_dec(v_a_1093_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1108_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1105_; 
v___x_1101_ = lean_box(0);
lean_inc(v_n_1092_);
v___x_1102_ = l_List_range(v_n_1092_);
v___x_1103_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__0(v_i_1091_, v_n_1092_, v_head_1096_, v___x_1101_, v___x_1102_);
lean_dec(v_head_1096_);
if (v_isShared_1100_ == 0)
{
lean_ctor_set(v___x_1099_, 1, v_a_1094_);
lean_ctor_set(v___x_1099_, 0, v___x_1103_);
v___x_1105_ = v___x_1099_;
goto v_reusejp_1104_;
}
else
{
lean_object* v_reuseFailAlloc_1107_; 
v_reuseFailAlloc_1107_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1107_, 0, v___x_1103_);
lean_ctor_set(v_reuseFailAlloc_1107_, 1, v_a_1094_);
v___x_1105_ = v_reuseFailAlloc_1107_;
goto v_reusejp_1104_;
}
v_reusejp_1104_:
{
lean_object* v___x_1106_; 
v___x_1106_ = lp_Matmul4x4_List_mapTR_loop___at___00List_mapTR_loop___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__1_spec__1(v_n_1092_, v_i_1091_, v_tail_1097_, v___x_1105_);
return v___x_1106_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_mapTR_loop___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__1___boxed(lean_object* v_i_1109_, lean_object* v_n_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_){
_start:
{
lean_object* v_res_1113_; 
v_res_1113_ = lp_Matmul4x4_List_mapTR_loop___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__1(v_i_1109_, v_n_1110_, v_a_1111_, v_a_1112_);
lean_dec(v_i_1109_);
return v_res_1113_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__2(lean_object* v_n_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_){
_start:
{
if (lean_obj_tag(v_a_1115_) == 0)
{
lean_object* v___x_1117_; 
lean_dec(v_n_1114_);
v___x_1117_ = lean_array_to_list(v_a_1116_);
return v___x_1117_;
}
else
{
lean_object* v_head_1118_; lean_object* v_tail_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; 
v_head_1118_ = lean_ctor_get(v_a_1115_, 0);
v_tail_1119_ = lean_ctor_get(v_a_1115_, 1);
lean_inc_n(v_n_1114_, 2);
v___x_1120_ = l_List_range(v_n_1114_);
v___x_1121_ = lean_box(0);
v___x_1122_ = lp_Matmul4x4_List_mapTR_loop___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__1(v_head_1118_, v_n_1114_, v___x_1120_, v___x_1121_);
v___x_1123_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_1116_, v___x_1122_);
v_a_1115_ = v_tail_1119_;
v_a_1116_ = v___x_1123_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__2___boxed(lean_object* v_n_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_){
_start:
{
lean_object* v_res_1128_; 
v_res_1128_ = lp_Matmul4x4___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__2(v_n_1125_, v_a_1126_, v_a_1127_);
lean_dec(v_a_1126_);
return v_res_1128_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_expectedMatmulOutputs(lean_object* v_n_1131_){
_start:
{
lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; 
lean_inc(v_n_1131_);
v___x_1132_ = l_List_range(v_n_1131_);
v___x_1133_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Spec_expectedMatmulOutputs___closed__0));
v___x_1134_ = lp_Matmul4x4___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Matmul4x4_Spec_expectedMatmulOutputs_spec__2(v_n_1131_, v___x_1132_, v___x_1133_);
lean_dec(v___x_1132_);
return v___x_1134_;
}
}
LEAN_EXPORT uint8_t lp_Matmul4x4_List_beq___at___00List_beq___at___00Matmul4x4_Spec_scoreMatmul_spec__0_spec__0(lean_object* v_x_1135_, lean_object* v_x_1136_){
_start:
{
if (lean_obj_tag(v_x_1135_) == 0)
{
if (lean_obj_tag(v_x_1136_) == 0)
{
uint8_t v___x_1137_; 
v___x_1137_ = 1;
return v___x_1137_;
}
else
{
uint8_t v___x_1138_; 
v___x_1138_ = 0;
return v___x_1138_;
}
}
else
{
if (lean_obj_tag(v_x_1136_) == 0)
{
uint8_t v___x_1139_; 
v___x_1139_ = 0;
return v___x_1139_;
}
else
{
lean_object* v_head_1140_; lean_object* v_head_1141_; lean_object* v_tail_1142_; lean_object* v_tail_1143_; lean_object* v_fst_1144_; lean_object* v_snd_1145_; lean_object* v_fst_1146_; lean_object* v_snd_1147_; uint8_t v___x_1148_; 
v_head_1140_ = lean_ctor_get(v_x_1135_, 0);
v_head_1141_ = lean_ctor_get(v_x_1136_, 0);
v_tail_1142_ = lean_ctor_get(v_x_1135_, 1);
v_tail_1143_ = lean_ctor_get(v_x_1136_, 1);
v_fst_1144_ = lean_ctor_get(v_head_1140_, 0);
v_snd_1145_ = lean_ctor_get(v_head_1140_, 1);
v_fst_1146_ = lean_ctor_get(v_head_1141_, 0);
v_snd_1147_ = lean_ctor_get(v_head_1141_, 1);
v___x_1148_ = lp_Matmul4x4_List_beq___at___00Matmul4x4_Spec_polyInsert_spec__0(v_fst_1144_, v_fst_1146_);
if (v___x_1148_ == 0)
{
return v___x_1148_;
}
else
{
uint8_t v___x_1149_; 
v___x_1149_ = lean_int_dec_eq(v_snd_1145_, v_snd_1147_);
if (v___x_1149_ == 0)
{
return v___x_1149_;
}
else
{
v_x_1135_ = v_tail_1142_;
v_x_1136_ = v_tail_1143_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_beq___at___00List_beq___at___00Matmul4x4_Spec_scoreMatmul_spec__0_spec__0___boxed(lean_object* v_x_1151_, lean_object* v_x_1152_){
_start:
{
uint8_t v_res_1153_; lean_object* v_r_1154_; 
v_res_1153_ = lp_Matmul4x4_List_beq___at___00List_beq___at___00Matmul4x4_Spec_scoreMatmul_spec__0_spec__0(v_x_1151_, v_x_1152_);
lean_dec(v_x_1152_);
lean_dec(v_x_1151_);
v_r_1154_ = lean_box(v_res_1153_);
return v_r_1154_;
}
}
LEAN_EXPORT uint8_t lp_Matmul4x4_List_beq___at___00Matmul4x4_Spec_scoreMatmul_spec__0(lean_object* v_x_1155_, lean_object* v_x_1156_){
_start:
{
if (lean_obj_tag(v_x_1155_) == 0)
{
if (lean_obj_tag(v_x_1156_) == 0)
{
uint8_t v___x_1157_; 
v___x_1157_ = 1;
return v___x_1157_;
}
else
{
uint8_t v___x_1158_; 
v___x_1158_ = 0;
return v___x_1158_;
}
}
else
{
if (lean_obj_tag(v_x_1156_) == 0)
{
uint8_t v___x_1159_; 
v___x_1159_ = 0;
return v___x_1159_;
}
else
{
lean_object* v_head_1160_; lean_object* v_tail_1161_; lean_object* v_head_1162_; lean_object* v_tail_1163_; uint8_t v___x_1164_; 
v_head_1160_ = lean_ctor_get(v_x_1155_, 0);
v_tail_1161_ = lean_ctor_get(v_x_1155_, 1);
v_head_1162_ = lean_ctor_get(v_x_1156_, 0);
v_tail_1163_ = lean_ctor_get(v_x_1156_, 1);
v___x_1164_ = lp_Matmul4x4_List_beq___at___00List_beq___at___00Matmul4x4_Spec_scoreMatmul_spec__0_spec__0(v_head_1160_, v_head_1162_);
if (v___x_1164_ == 0)
{
return v___x_1164_;
}
else
{
v_x_1155_ = v_tail_1161_;
v_x_1156_ = v_tail_1163_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_beq___at___00Matmul4x4_Spec_scoreMatmul_spec__0___boxed(lean_object* v_x_1166_, lean_object* v_x_1167_){
_start:
{
uint8_t v_res_1168_; lean_object* v_r_1169_; 
v_res_1168_ = lp_Matmul4x4_List_beq___at___00Matmul4x4_Spec_scoreMatmul_spec__0(v_x_1166_, v_x_1167_);
lean_dec(v_x_1167_);
lean_dec(v_x_1166_);
v_r_1169_ = lean_box(v_res_1168_);
return v_r_1169_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_scoreMatmul(lean_object* v_n_1170_, lean_object* v_p_1171_){
_start:
{
lean_object* v___x_1172_; lean_object* v___x_1173_; 
v___x_1172_ = lp_Matmul4x4_Matmul4x4_Spec_symbolicInputs(v_n_1170_);
v___x_1173_ = lp_Matmul4x4_Matmul4x4_Spec_simulate(v_p_1171_, v___x_1172_);
if (lean_obj_tag(v___x_1173_) == 0)
{
lean_object* v___x_1174_; 
lean_dec(v_n_1170_);
v___x_1174_ = lean_box(0);
return v___x_1174_;
}
else
{
lean_object* v_val_1175_; lean_object* v___x_1177_; uint8_t v_isShared_1178_; uint8_t v_isSharedCheck_1187_; 
v_val_1175_ = lean_ctor_get(v___x_1173_, 0);
v_isSharedCheck_1187_ = !lean_is_exclusive(v___x_1173_);
if (v_isSharedCheck_1187_ == 0)
{
v___x_1177_ = v___x_1173_;
v_isShared_1178_ = v_isSharedCheck_1187_;
goto v_resetjp_1176_;
}
else
{
lean_inc(v_val_1175_);
lean_dec(v___x_1173_);
v___x_1177_ = lean_box(0);
v_isShared_1178_ = v_isSharedCheck_1187_;
goto v_resetjp_1176_;
}
v_resetjp_1176_:
{
lean_object* v_fst_1179_; lean_object* v_snd_1180_; lean_object* v___x_1181_; uint8_t v___x_1182_; 
v_fst_1179_ = lean_ctor_get(v_val_1175_, 0);
lean_inc(v_fst_1179_);
v_snd_1180_ = lean_ctor_get(v_val_1175_, 1);
lean_inc(v_snd_1180_);
lean_dec(v_val_1175_);
v___x_1181_ = lp_Matmul4x4_Matmul4x4_Spec_expectedMatmulOutputs(v_n_1170_);
v___x_1182_ = lp_Matmul4x4_List_beq___at___00Matmul4x4_Spec_scoreMatmul_spec__0(v_fst_1179_, v___x_1181_);
lean_dec(v___x_1181_);
lean_dec(v_fst_1179_);
if (v___x_1182_ == 0)
{
lean_object* v___x_1183_; 
lean_dec(v_snd_1180_);
lean_del_object(v___x_1177_);
v___x_1183_ = lean_box(0);
return v___x_1183_;
}
else
{
lean_object* v___x_1185_; 
if (v_isShared_1178_ == 0)
{
lean_ctor_set(v___x_1177_, 0, v_snd_1180_);
v___x_1185_ = v___x_1177_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v_snd_1180_);
v___x_1185_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
return v___x_1185_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_instReadCost(lean_object* v_x_1188_){
_start:
{
lean_object* v_s1_1190_; lean_object* v_s2_1191_; 
if (lean_obj_tag(v_x_1188_) == 0)
{
lean_object* v_src_1195_; lean_object* v___x_1196_; 
v_src_1195_ = lean_ctor_get(v_x_1188_, 1);
lean_inc(v_src_1195_);
lean_dec_ref_known(v_x_1188_, 2);
v___x_1196_ = lp_Matmul4x4_Matmul4x4_Spec_addrCost(v_src_1195_);
return v___x_1196_;
}
else
{
lean_object* v_s1_1197_; lean_object* v_s2_1198_; 
v_s1_1197_ = lean_ctor_get(v_x_1188_, 1);
lean_inc(v_s1_1197_);
v_s2_1198_ = lean_ctor_get(v_x_1188_, 2);
lean_inc(v_s2_1198_);
lean_dec_ref(v_x_1188_);
v_s1_1190_ = v_s1_1197_;
v_s2_1191_ = v_s2_1198_;
goto v___jp_1189_;
}
v___jp_1189_:
{
lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; 
v___x_1192_ = lp_Matmul4x4_Matmul4x4_Spec_addrCost(v_s1_1190_);
v___x_1193_ = lp_Matmul4x4_Matmul4x4_Spec_addrCost(v_s2_1191_);
v___x_1194_ = lean_nat_add(v___x_1192_, v___x_1193_);
lean_dec(v___x_1193_);
lean_dec(v___x_1192_);
return v___x_1194_;
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_Program_cost_spec__0(lean_object* v_x_1199_, lean_object* v_x_1200_){
_start:
{
if (lean_obj_tag(v_x_1200_) == 0)
{
return v_x_1199_;
}
else
{
lean_object* v_head_1201_; lean_object* v_tail_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; 
v_head_1201_ = lean_ctor_get(v_x_1200_, 0);
lean_inc(v_head_1201_);
v_tail_1202_ = lean_ctor_get(v_x_1200_, 1);
lean_inc(v_tail_1202_);
lean_dec_ref_known(v_x_1200_, 2);
v___x_1203_ = lp_Matmul4x4_Matmul4x4_Spec_instReadCost(v_head_1201_);
v___x_1204_ = lean_nat_add(v_x_1199_, v___x_1203_);
lean_dec(v___x_1203_);
lean_dec(v_x_1199_);
v_x_1199_ = v___x_1204_;
v_x_1200_ = v_tail_1202_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_Program_cost_spec__1(lean_object* v_x_1206_, lean_object* v_x_1207_){
_start:
{
if (lean_obj_tag(v_x_1207_) == 0)
{
return v_x_1206_;
}
else
{
lean_object* v_head_1208_; lean_object* v_tail_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; 
v_head_1208_ = lean_ctor_get(v_x_1207_, 0);
lean_inc(v_head_1208_);
v_tail_1209_ = lean_ctor_get(v_x_1207_, 1);
lean_inc(v_tail_1209_);
lean_dec_ref_known(v_x_1207_, 2);
v___x_1210_ = lp_Matmul4x4_Matmul4x4_Spec_addrCost(v_head_1208_);
v___x_1211_ = lean_nat_add(v_x_1206_, v___x_1210_);
lean_dec(v___x_1210_);
lean_dec(v_x_1206_);
v_x_1206_ = v___x_1211_;
v_x_1207_ = v_tail_1209_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Spec_Program_cost(lean_object* v_p_1213_){
_start:
{
lean_object* v_ops_1214_; lean_object* v_outputs_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; 
v_ops_1214_ = lean_ctor_get(v_p_1213_, 1);
lean_inc(v_ops_1214_);
v_outputs_1215_ = lean_ctor_get(v_p_1213_, 2);
lean_inc(v_outputs_1215_);
lean_dec_ref(v_p_1213_);
v___x_1216_ = lean_unsigned_to_nat(0u);
v___x_1217_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_Program_cost_spec__0(v___x_1216_, v_ops_1214_);
v___x_1218_ = lp_Matmul4x4_List_foldl___at___00Matmul4x4_Spec_Program_cost_spec__1(v___x_1216_, v_outputs_1215_);
v___x_1219_ = lean_nat_add(v___x_1217_, v___x_1218_);
lean_dec(v___x_1218_);
lean_dec(v___x_1217_);
return v___x_1219_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Matmul4x4_Matmul4x4_Locked_Spec(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
