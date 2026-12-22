import Harness.Proofs.ProcessResultsEditStrings

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Edit
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

open ToolsEffects (body1e7f body1e7fFound)
variable {s t origin : CPU} {xs ys : Bytes}

private theorem at1fa0 (h : ToolsTrace.Cursor body1e7f origin s 0x1fa0) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1fa7 ∧ gpr t = setReg (gpr s) 3 0x10000c000 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1fa7
    (lea_r64_effect_step 0x100001fa0 0x48 (by decide) 3 (.rip 0xa059) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001fa0 0x48 (by decide) 3 (.rip 0xa059) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem at1fa7 (h : ToolsTrace.Cursor body1e7f origin s 0x1fa7) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1fae ∧ gpr t = setReg (gpr s) 6 0x1000030b2 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1fae
    (lea_r64_effect_step 0x100001fa7 0x48 (by decide) 6 (.rip 0x1104) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001fa7 0x48 (by decide) 6 (.rip 0x1104) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1fae (h : ToolsTrace.Cursor body1e7f origin s 0x1fae) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1fb1 ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1fb1
    (mov_r64_r64_effect_step 0x100001fae 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001fae 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1fb6 (h : ToolsTrace.Cursor body1e7f origin s 0x1fb6) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1fbd ∧ gpr t = setReg (gpr s) 6 0x10002c0d0 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1fbd
    (lea_r64_effect_step 0x100001fb6 0x48 (by decide) 6 (.rip 0x2a113) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001fb6 0x48 (by decide) 6 (.rip 0x2a113) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1fbd (h : ToolsTrace.Cursor body1e7f origin s 0x1fbd) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1fc0 ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1fc0
    (mov_r64_r64_effect_step 0x100001fbd 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001fbd 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1fc5 (h : ToolsTrace.Cursor body1e7f origin s 0x1fc5) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1fcc ∧ gpr t = setReg (gpr s) 6 0x10000303b := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1fcc
    (lea_r64_effect_step 0x100001fc5 0x48 (by decide) 6 (.rip 0x106f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001fc5 0x48 (by decide) 6 (.rip 0x106f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1fcc (h : ToolsTrace.Cursor body1e7f origin s 0x1fcc) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1fcf ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1fcf
    (mov_r64_r64_effect_step 0x100001fcc 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001fcc 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1fd4 (h : ToolsTrace.Cursor body1e7f origin s 0x1fd4) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1fdb ∧ gpr t = setReg (gpr s) 6 0x100030210 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1fdb
    (lea_r64_effect_step 0x100001fd4 0x48 (by decide) 6 (.rip 0x2e235) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001fd4 0x48 (by decide) 6 (.rip 0x2e235) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1fdb (h : ToolsTrace.Cursor body1e7f origin s 0x1fdb) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1c22 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c22
    (jmp_rel32_effect_step_data 0x100001fdb 0xfffffc42 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100001fdb 0xfffffc42 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem chmodSuccess (tail : GuardedTail) (site : Binary.Site body1e7f s 0x1fa0)
    (buf : PartialReply s []) (room : ToolsShared.Room s)
    (path : Source s 0x10002c0d0 xs) (last : Source s 0x100030210 ys)
    (len : xs.length ≤ 255) (size : ys.length ≤ 255) :
    ∃ t, Away s t ∧ Output s t (true, literal "mode of " ++ xs ++ literal " is now 0" ++ ys) := by
  have firstSize : (literal "mode of ").length = 8 := by decide
  have middleSize : (literal " is now 0").length = 9 := by decide
  obtain ⟨t0,p0,e0⟩ := at1fa0 site.tracked
  have h0 := Part.start buf room p0 (by change gpr t0 4 = _; rw [e0]; rfl) (by rw [e0]; rfl) (by decide)
  obtain ⟨a1,pa1,ea1⟩ := at1fa7 h0.here.tracked
  obtain ⟨b1,pb1,eb1⟩ := at1fae pa1
  obtain ⟨t1,h1⟩ := h0.put (ret := 0x1fb6) (Source.literal .modeOf buf.image) pb1
    (by change gpr b1 4 = _; rw [eb1,ea1]; rfl) (by rw [eb1,ea1]; rfl)
    (by rw [eb1,ea1]; rfl) (by rw [eb1,ea1]; rfl) body1e7fFound
    (by unfold ProcessTools.OffGate; rw [pb1.rip]; decide)
    (fun space => ToolsTrace.direct pb1.toSite space 0x1190 0x1fb6
      0xfffff1da rfl rfl rfl rfl (by decide)) (by decide)
    (by decide)
    (by decide)
  obtain ⟨a2,pa2,ea2⟩ := at1fb6 h1.here.tracked
  obtain ⟨b2,pb2,eb2⟩ := at1fbd pa2
  obtain ⟨t2,h2⟩ := h1.put (ret := 0x1fc5) path pb2
    (by change gpr b2 4 = _; rw [eb2,ea2]; rfl) (by rw [eb2,ea2]; rfl)
    (by rw [eb2,ea2]; rfl) (by rw [eb2,ea2]; rfl) body1e7fFound
    (by unfold ProcessTools.OffGate; rw [pb2.rip]; decide)
    (fun space => ToolsTrace.direct pb2.toSite space 0x1190 0x1fc5
      0xfffff1cb rfl rfl rfl rfl (by decide)) (by decide)
    (by decide)
    (by change 8 + xs.length ≤ _; omega)
  obtain ⟨a3,pa3,ea3⟩ := at1fc5 h2.here.tracked
  obtain ⟨b3,pb3,eb3⟩ := at1fcc pa3
  obtain ⟨t3,h3⟩ := h2.put (ret := 0x1fd4) (Source.literal .nowMode buf.image) pb3
    (by change gpr b3 4 = _; rw [eb3,ea3]; rfl) (by rw [eb3,ea3]; rfl)
    (by rw [eb3,ea3]; rfl) (by rw [eb3,ea3]; rfl) body1e7fFound
    (by unfold ProcessTools.OffGate; rw [pb3.rip]; decide)
    (fun space => ToolsTrace.direct pb3.toSite space 0x1190 0x1fd4
      0xfffff1bc rfl rfl rfl rfl (by decide)) (by decide)
    (by change (literal "mode of " ++ xs).length < _; rw [List.length_append,firstSize]; omega)
    (by change (literal "mode of " ++ xs).length + 9 ≤ _; rw [List.length_append,firstSize]; omega)
  obtain ⟨a4,pa4,ea4⟩ := at1fd4 h3.here.tracked
  obtain ⟨b4,pb4,eb4⟩ := at1fdb pa4
  have used : ((literal "mode of " ++ xs) ++ literal " is now 0").length =
      8 + xs.length + 9 := by rw [List.length_append,List.length_append,firstSize,middleSize]
  change Part s t3 body1e7f 0x1fd4 ((literal "mode of " ++ xs) ++ literal " is now 0") at h3
  have out := h3.finish tail last pb4 (by change gpr b4 4 = _; rw [eb4,ea4]; rfl)
    (by rw [eb4,ea4]; rfl) (by rw [eb4,ea4]; rfl) (by omega) (by omega) (by omega)
  simpa only [List.append_assoc] using out

end JobChannel.HTTPS.Agent.ProcessResults.Edit
