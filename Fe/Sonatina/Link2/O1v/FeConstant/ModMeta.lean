import Fe.Sonatina.Stage3.Steps.SelectCheck
import Fe.Sonatina.Link2.O1v.FeConstant.ModDecls
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_0
import Fe.Sonatina.Link2.O1v.FeConstant.ModFns_1

namespace Fe.Link2.O1v.FeConstant

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

noncomputable def mmod_0 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_1], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_1 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_2], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_2 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_3], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_3 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_4], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_4 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_4, mfn_6, mfn_11, mfn_8, mfn_9, mfn_10], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_5 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_5, mfn_6, mfn_7, mfn_8, mfn_9, mfn_10], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_6 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_5, mfn_6, mfn_7, mfn_12, mfn_9, mfn_10], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_7 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_5, mfn_6, mfn_13, mfn_14, mfn_9, mfn_10], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_8 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_5, mfn_6, mfn_15, mfn_16, mfn_9, mfn_10], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_9 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_5, mfn_17, mfn_18, mfn_19, mfn_9, mfn_10], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_10 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_5, mfn_20, mfn_21, mfn_22, mfn_9, mfn_10], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_11 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_5, mfn_20, mfn_23, mfn_24, mfn_9, mfn_10], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_12 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_5, mfn_20, mfn_26, mfn_24, mfn_9, mfn_10], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_13 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_5, mfn_20, mfn_27, mfn_24, mfn_9, mfn_10], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_14 : HModule := { structs := mStructs, funcs := [mfn_30, mfn_5, mfn_20, mfn_33, mfn_36, mfn_9, mfn_10], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_15 : HModule := { structs := mStructs, funcs := [mfn_30, mfn_5, mfn_20, mfn_37, mfn_36, mfn_38, mfn_10], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_16 : HModule := { structs := mStructs, funcs := [mfn_39, mfn_40, mfn_41, mfn_43, mfn_44, mfn_45, mfn_46], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_17 : HModule := { structs := mStructs, funcs := ([mfn_39, mfn_40, mfn_41, mfn_43, mfn_44, mfn_45, mfn_46, mfn_53, mfn_110, mfn_111, mfn_120, mfn_57, mfn_113, mfn_114, mfn_115, mfn_116, mfn_62, mfn_63, mfn_64, mfn_123, mfn_124, mfn_102, mfn_117, mfn_103, mfn_118, mfn_119, mfn_72, mfn_73, mfn_74, mfn_75, mfn_76, mfn_125] ++ [mfn_78, mfn_79, mfn_126, mfn_81, mfn_104, mfn_83, mfn_84, mfn_85, mfn_86, mfn_87, mfn_105, mfn_89, mfn_127, mfn_91, mfn_92, mfn_106, mfn_107, mfn_108, mfn_109, mfn_97, mfn_128, mfn_99, mfn_100]), fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_18 : HModule := { structs := mStructs, funcs := ([mfn_47, mfn_40, mfn_48, mfn_49, mfn_50, mfn_51, mfn_52, mfn_53, mfn_54, mfn_55, mfn_56, mfn_57, mfn_58, mfn_59, mfn_60, mfn_61, mfn_62, mfn_63, mfn_64, mfn_65, mfn_66, mfn_67, mfn_68, mfn_69, mfn_70, mfn_71, mfn_72, mfn_73, mfn_74, mfn_75, mfn_76, mfn_77] ++ [mfn_78, mfn_79, mfn_80, mfn_81, mfn_82, mfn_83, mfn_84, mfn_85, mfn_86, mfn_87, mfn_88, mfn_89, mfn_90, mfn_91, mfn_92, mfn_93, mfn_94, mfn_95, mfn_96, mfn_97, mfn_98, mfn_99, mfn_100]), fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_19 : HModule := { structs := mStructs, funcs := ([mfn_53, mfn_54, mfn_55, mfn_48, mfn_56, mfn_57, mfn_58, mfn_59, mfn_60, mfn_61, mfn_62, mfn_63, mfn_47, mfn_49, mfn_40, mfn_64, mfn_65, mfn_66, mfn_50, mfn_67, mfn_68, mfn_69, mfn_70, mfn_71, mfn_72, mfn_73, mfn_74, mfn_75, mfn_76, mfn_77, mfn_78, mfn_79] ++ [mfn_80, mfn_81, mfn_51, mfn_82, mfn_83, mfn_84, mfn_85, mfn_86, mfn_87, mfn_88, mfn_89, mfn_52, mfn_90, mfn_91, mfn_92, mfn_93, mfn_94, mfn_95, mfn_96, mfn_97, mfn_98, mfn_99, mfn_100]), fixedLimit := mLim, globals := mGlobals }

noncomputable def unopt : Select.Handover := { module := mmod_19, initEntry := "contract_init_root_FeConstant", runtimeEntry := "contract_runtime_root_FeConstant" }

end Fe.Link2.O1v.FeConstant
