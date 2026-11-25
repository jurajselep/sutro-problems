// Lean compiler output
// Module: Matmul4x4.Locked.CheckGate
// Imports: public import Init public meta import Init public import Lean public import Matmul4x4.Locked.Spec public import Matmul4x4.UpperBound public import Matmul4x4.LowerBound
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
extern lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_instInhabitedExportedAxiomsState;
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
extern lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_exportedAxiomsExt;
lean_object* l_Lean_PersistentEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_ExportedAxiomsState_find_x3f___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_to_list(lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_List_elem___at___00__private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt_spec__0(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_List_toString___at___00Lean_resolveUniqueNamespace___at___00Lean_Elab_OpenDecl_elabOpenDecl___at___00Lean_Elab_Command_elabOpen_spec__0_spec__4_spec__5(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_importedRelevantConstants_spec__0_spec__0_spec__1_spec__10_spec__12_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "propext"};
static const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__0 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__0_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__0_value),LEAN_SCALAR_PTR_LITERAL(53, 150, 49, 30, 125, 3, 39, 172)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__1 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__1_value;
static const lean_string_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Classical"};
static const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__2 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__2_value;
static const lean_string_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "choice"};
static const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__3 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__3_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__2_value),LEAN_SCALAR_PTR_LITERAL(40, 236, 220, 79, 38, 141, 161, 150)}};
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__4_value_aux_0),((lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__3_value),LEAN_SCALAR_PTR_LITERAL(76, 246, 154, 249, 193, 98, 251, 55)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__4 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__4_value;
static const lean_string_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Quot"};
static const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__5 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__5_value;
static const lean_string_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "sound"};
static const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__6 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__6_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__5_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__7_value_aux_0),((lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__6_value),LEAN_SCALAR_PTR_LITERAL(255, 255, 230, 69, 40, 79, 199, 28)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__7 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__7_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__8 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__8_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__4_value),((lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__8_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__9 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__9_value;
static const lean_ctor_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__1_value),((lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__9_value)}};
static const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__10 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__10_value;
LEAN_EXPORT const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms___closed__10_value;
LEAN_EXPORT lean_object* lp_Matmul4x4_Lean_collectAxioms___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Lean_collectAxioms___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Lean_collectAxioms___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Lean_collectAxioms___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "FORBIDDEN AXIOMS in "};
static const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms___closed__0 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms___closed__0_value;
static const lean_string_object lp_Matmul4x4_Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms___closed__1 = (const lean_object*)&lp_Matmul4x4_Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms___closed__1_value;
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_Matmul4x4_Lean_collectAxioms___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__0___redArg(lean_object* v_constName_24_, lean_object* v___y_25_){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v_env_29_; uint8_t v___x_30_; lean_object* v_privateEnv_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v_s_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_27_ = l___private_Lean_Util_CollectAxioms_0__Lean_instInhabitedExportedAxiomsState;
v___x_28_ = lean_st_ref_get(v___y_25_);
v_env_29_ = lean_ctor_get(v___x_28_, 0);
lean_inc_ref_n(v_env_29_, 2);
lean_dec(v___x_28_);
v___x_30_ = 0;
v_privateEnv_31_ = l_Lean_Environment_setExporting(v_env_29_, v___x_30_);
v___x_32_ = l___private_Lean_Util_CollectAxioms_0__Lean_exportedAxiomsExt;
v___x_33_ = lean_box(2);
v___x_34_ = lean_box(0);
v_s_35_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_27_, v___x_32_, v_env_29_, v___x_33_, v___x_34_, v___x_30_);
v___x_36_ = lean_alloc_closure((void*)(l___private_Lean_Util_CollectAxioms_0__Lean_ExportedAxiomsState_find_x3f___boxed), 3, 1);
lean_closure_set(v___x_36_, 0, v_s_35_);
v___x_37_ = lean_alloc_closure((void*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___boxed), 4, 2);
lean_closure_set(v___x_37_, 0, v___x_36_);
lean_closure_set(v___x_37_, 1, v_constName_24_);
v___x_38_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(v_privateEnv_31_, v___x_37_);
v___x_39_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Lean_collectAxioms___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__0___redArg___boxed(lean_object* v_constName_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = lp_Matmul4x4_Lean_collectAxioms___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__0___redArg(v_constName_40_, v___y_41_);
lean_dec(v___y_41_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Lean_collectAxioms___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__0(lean_object* v_constName_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = lp_Matmul4x4_Lean_collectAxioms___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__0___redArg(v_constName_44_, v___y_48_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Lean_collectAxioms___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__0___boxed(lean_object* v_constName_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_){
_start:
{
lean_object* v_res_57_; 
v_res_57_ = lp_Matmul4x4_Lean_collectAxioms___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__0(v_constName_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_);
lean_dec(v___y_55_);
lean_dec_ref(v___y_54_);
lean_dec(v___y_53_);
lean_dec_ref(v___y_52_);
return v_res_57_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__1___redArg(lean_object* v_as_58_, size_t v_sz_59_, size_t v_i_60_, lean_object* v_b_61_){
_start:
{
lean_object* v_a_64_; uint8_t v___x_68_; 
v___x_68_ = lean_usize_dec_lt(v_i_60_, v_sz_59_);
if (v___x_68_ == 0)
{
lean_object* v___x_69_; 
v___x_69_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_69_, 0, v_b_61_);
return v___x_69_;
}
else
{
lean_object* v_a_70_; lean_object* v___x_71_; uint8_t v___x_72_; 
v_a_70_ = lean_array_uget_borrowed(v_as_58_, v_i_60_);
v___x_71_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Locked_CheckGate_allowedAxioms));
v___x_72_ = l_List_elem___at___00__private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt_spec__0(v_a_70_, v___x_71_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; 
lean_inc(v_a_70_);
v___x_73_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_73_, 0, v_a_70_);
lean_ctor_set(v___x_73_, 1, v_b_61_);
v_a_64_ = v___x_73_;
goto v___jp_63_;
}
else
{
v_a_64_ = v_b_61_;
goto v___jp_63_;
}
}
v___jp_63_:
{
size_t v___x_65_; size_t v___x_66_; 
v___x_65_ = ((size_t)1ULL);
v___x_66_ = lean_usize_add(v_i_60_, v___x_65_);
v_i_60_ = v___x_66_;
v_b_61_ = v_a_64_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__1___redArg___boxed(lean_object* v_as_74_, lean_object* v_sz_75_, lean_object* v_i_76_, lean_object* v_b_77_, lean_object* v___y_78_){
_start:
{
size_t v_sz_boxed_79_; size_t v_i_boxed_80_; lean_object* v_res_81_; 
v_sz_boxed_79_ = lean_unbox_usize(v_sz_75_);
lean_dec(v_sz_75_);
v_i_boxed_80_ = lean_unbox_usize(v_i_76_);
lean_dec(v_i_76_);
v_res_81_ = lp_Matmul4x4___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__1___redArg(v_as_74_, v_sz_boxed_79_, v_i_boxed_80_, v_b_77_);
lean_dec_ref(v_as_74_);
return v_res_81_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms(lean_object* v_declName_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_){
_start:
{
lean_object* v___x_90_; lean_object* v_a_91_; lean_object* v___x_93_; uint8_t v_isShared_94_; uint8_t v_isSharedCheck_131_; 
lean_inc(v_declName_84_);
v___x_90_ = lp_Matmul4x4_Lean_collectAxioms___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__0___redArg(v_declName_84_, v_a_88_);
v_a_91_ = lean_ctor_get(v___x_90_, 0);
v_isSharedCheck_131_ = !lean_is_exclusive(v___x_90_);
if (v_isSharedCheck_131_ == 0)
{
v___x_93_ = v___x_90_;
v_isShared_94_ = v_isSharedCheck_131_;
goto v_resetjp_92_;
}
else
{
lean_inc(v_a_91_);
lean_dec(v___x_90_);
v___x_93_ = lean_box(0);
v_isShared_94_ = v_isSharedCheck_131_;
goto v_resetjp_92_;
}
v_resetjp_92_:
{
lean_object* v___x_100_; size_t v_sz_101_; size_t v___x_102_; lean_object* v___x_103_; 
v___x_100_ = lean_box(0);
v_sz_101_ = lean_array_size(v_a_91_);
v___x_102_ = ((size_t)0ULL);
v___x_103_ = lp_Matmul4x4___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__1___redArg(v_a_91_, v_sz_101_, v___x_102_, v___x_100_);
if (lean_obj_tag(v___x_103_) == 0)
{
lean_object* v_a_104_; lean_object* v___x_106_; uint8_t v_isShared_107_; uint8_t v_isSharedCheck_130_; 
v_a_104_ = lean_ctor_get(v___x_103_, 0);
v_isSharedCheck_130_ = !lean_is_exclusive(v___x_103_);
if (v_isSharedCheck_130_ == 0)
{
v___x_106_ = v___x_103_;
v_isShared_107_ = v_isSharedCheck_130_;
goto v_resetjp_105_;
}
else
{
lean_inc(v_a_104_);
lean_dec(v___x_103_);
v___x_106_ = lean_box(0);
v_isShared_107_ = v_isSharedCheck_130_;
goto v_resetjp_105_;
}
v_resetjp_105_:
{
uint8_t v___x_108_; 
v___x_108_ = l_List_isEmpty___redArg(v_a_104_);
if (v___x_108_ == 0)
{
uint8_t v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_118_; 
lean_del_object(v___x_93_);
lean_dec(v_a_91_);
v___x_109_ = 1;
v___x_110_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms___closed__0));
v___x_111_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_84_, v___x_109_);
v___x_112_ = lean_string_append(v___x_110_, v___x_111_);
lean_dec_ref(v___x_111_);
v___x_113_ = ((lean_object*)(lp_Matmul4x4_Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms___closed__1));
v___x_114_ = lean_string_append(v___x_112_, v___x_113_);
v___x_115_ = l_List_toString___at___00Lean_resolveUniqueNamespace___at___00Lean_Elab_OpenDecl_elabOpenDecl___at___00Lean_Elab_Command_elabOpen_spec__0_spec__4_spec__5(v_a_104_);
v___x_116_ = lean_string_append(v___x_114_, v___x_115_);
lean_dec_ref(v___x_115_);
if (v_isShared_107_ == 0)
{
lean_ctor_set_tag(v___x_106_, 3);
lean_ctor_set(v___x_106_, 0, v___x_116_);
v___x_118_ = v___x_106_;
goto v_reusejp_117_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v___x_116_);
v___x_118_ = v_reuseFailAlloc_129_;
goto v_reusejp_117_;
}
v_reusejp_117_:
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v_a_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_128_; 
v___x_119_ = l_Lean_MessageData_ofFormat(v___x_118_);
v___x_120_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_importedRelevantConstants_spec__0_spec__0_spec__1_spec__10_spec__12_spec__14___redArg(v___x_119_, v_a_85_, v_a_86_, v_a_87_, v_a_88_);
v_a_121_ = lean_ctor_get(v___x_120_, 0);
v_isSharedCheck_128_ = !lean_is_exclusive(v___x_120_);
if (v_isSharedCheck_128_ == 0)
{
v___x_123_ = v___x_120_;
v_isShared_124_ = v_isSharedCheck_128_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_a_121_);
lean_dec(v___x_120_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_128_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
lean_object* v___x_126_; 
if (v_isShared_124_ == 0)
{
v___x_126_ = v___x_123_;
goto v_reusejp_125_;
}
else
{
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v_a_121_);
v___x_126_ = v_reuseFailAlloc_127_;
goto v_reusejp_125_;
}
v_reusejp_125_:
{
return v___x_126_;
}
}
}
}
else
{
lean_del_object(v___x_106_);
lean_dec(v_a_104_);
lean_dec(v_declName_84_);
goto v___jp_95_;
}
}
}
else
{
lean_del_object(v___x_93_);
lean_dec(v_a_91_);
lean_dec(v_declName_84_);
return v___x_103_;
}
v___jp_95_:
{
lean_object* v___x_96_; lean_object* v___x_98_; 
v___x_96_ = lean_array_to_list(v_a_91_);
if (v_isShared_94_ == 0)
{
lean_ctor_set(v___x_93_, 0, v___x_96_);
v___x_98_ = v___x_93_;
goto v_reusejp_97_;
}
else
{
lean_object* v_reuseFailAlloc_99_; 
v_reuseFailAlloc_99_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_99_, 0, v___x_96_);
v___x_98_ = v_reuseFailAlloc_99_;
goto v_reusejp_97_;
}
v_reusejp_97_:
{
return v___x_98_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4_Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms___boxed(lean_object* v_declName_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
lean_object* v_res_138_; 
v_res_138_ = lp_Matmul4x4_Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms(v_declName_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
lean_dec(v_a_136_);
lean_dec_ref(v_a_135_);
lean_dec(v_a_134_);
lean_dec_ref(v_a_133_);
return v_res_138_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__1(lean_object* v_as_139_, size_t v_sz_140_, size_t v_i_141_, lean_object* v_b_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_){
_start:
{
lean_object* v___x_148_; 
v___x_148_ = lp_Matmul4x4___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__1___redArg(v_as_139_, v_sz_140_, v_i_141_, v_b_142_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* lp_Matmul4x4___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__1___boxed(lean_object* v_as_149_, lean_object* v_sz_150_, lean_object* v_i_151_, lean_object* v_b_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
size_t v_sz_boxed_158_; size_t v_i_boxed_159_; lean_object* v_res_160_; 
v_sz_boxed_158_ = lean_unbox_usize(v_sz_150_);
lean_dec(v_sz_150_);
v_i_boxed_159_ = lean_unbox_usize(v_i_151_);
lean_dec(v_i_151_);
v_res_160_ = lp_Matmul4x4___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Matmul4x4_Locked_CheckGate_verifyNoForbiddenAxioms_spec__1(v_as_149_, v_sz_boxed_158_, v_i_boxed_159_, v_b_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
lean_dec(v___y_154_);
lean_dec_ref(v___y_153_);
lean_dec_ref(v_as_149_);
return v_res_160_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Lean(uint8_t builtin);
lean_object* initialize_Matmul4x4_Matmul4x4_Locked_Spec(uint8_t builtin);
lean_object* initialize_Matmul4x4_Matmul4x4_UpperBound(uint8_t builtin);
lean_object* initialize_Matmul4x4_Matmul4x4_LowerBound(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Matmul4x4_Matmul4x4_Locked_CheckGate(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Matmul4x4_Matmul4x4_Locked_Spec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Matmul4x4_Matmul4x4_UpperBound(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Matmul4x4_Matmul4x4_LowerBound(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
