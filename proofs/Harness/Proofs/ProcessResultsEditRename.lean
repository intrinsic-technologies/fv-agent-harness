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

open ToolsEffects (body19ce body19ceFound)
variable {s t origin : CPU} {xs ys : Bytes}

private theorem at19ef (h : ToolsTrace.Cursor body19ce origin s 0x19ef) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x19f6 ∧ gpr t = setReg (gpr s) 3 0x10000c000 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x19f6
    (lea_r64_effect_step 0x1000019ef 0x48 (by decide) 3 (.rip 0xa60a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000019ef 0x48 (by decide) 3 (.rip 0xa60a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem at19f6 (h : ToolsTrace.Cursor body19ce origin s 0x19f6) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x19fd ∧ gpr t = setReg (gpr s) 6 0x100003222 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x19fd
    (lea_r64_effect_step 0x1000019f6 0x48 (by decide) 6 (.rip 0x1825) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000019f6 0x48 (by decide) 6 (.rip 0x1825) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at19fd (h : ToolsTrace.Cursor body19ce origin s 0x19fd) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a00 ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a00
    (mov_r64_r64_effect_step 0x1000019fd 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000019fd 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1a05 (h : ToolsTrace.Cursor body19ce origin s 0x1a05) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a0c ∧ gpr t = setReg (gpr s) 6 0x10002c0d0 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a0c
    (lea_r64_effect_step 0x100001a05 0x48 (by decide) 6 (.rip 0x2a6c4) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001a05 0x48 (by decide) 6 (.rip 0x2a6c4) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1a0c (h : ToolsTrace.Cursor body19ce origin s 0x1a0c) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a0f ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a0f
    (mov_r64_r64_effect_step 0x100001a0c 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001a0c 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1a14 (h : ToolsTrace.Cursor body19ce origin s 0x1a14) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a1b ∧ gpr t = setReg (gpr s) 6 0x10000319a := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a1b
    (lea_r64_effect_step 0x100001a14 0x48 (by decide) 6 (.rip 0x177f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001a14 0x48 (by decide) 6 (.rip 0x177f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1a1b (h : ToolsTrace.Cursor body19ce origin s 0x1a1b) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a1e ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a1e
    (mov_r64_r64_effect_step 0x100001a1b 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001a1b 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1a23 (h : ToolsTrace.Cursor body19ce origin s 0x1a23) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1a2a ∧ gpr t = setReg (gpr s) 6 0x100040220 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1a2a
    (lea_r64_effect_step 0x100001a23 0x48 (by decide) 6 (.rip 0x3e7f6) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001a23 0x48 (by decide) 6 (.rip 0x3e7f6) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1a2a (h : ToolsTrace.Cursor body19ce origin s 0x1a2a) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x1c22 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c22
    (jmp_rel32_effect_step_data 0x100001a2a 0x1f3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100001a2a 0x1f3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem renameSuccess (tail : GuardedTail) (site : Binary.Site body19ce s 0x19ef)
    (buf : PartialReply s []) (room : ToolsShared.Room s)
    (path : Source s 0x10002c0d0 xs) (last : Source s 0x100040220 ys)
    (len : xs.length ≤ 255) (size : ys.length ≤ 255) :
    ∃ t, Away s t ∧ Output s t (true, literal "renamed " ++ xs ++ literal " -> " ++ ys) := by
  have firstSize : (literal "renamed ").length = 8 := by decide
  have middleSize : (literal " -> ").length = 4 := by decide
  obtain ⟨t0,p0,e0⟩ := at19ef site.tracked
  have h0 := Part.start buf room p0 (by change gpr t0 4 = _; rw [e0]; rfl) (by rw [e0]; rfl) (by decide)
  obtain ⟨a1,pa1,ea1⟩ := at19f6 h0.here.tracked
  obtain ⟨b1,pb1,eb1⟩ := at19fd pa1
  obtain ⟨t1,h1⟩ := h0.put (ret := 0x1a05) (Source.literal .renamed buf.image) pb1
    (by change gpr b1 4 = _; rw [eb1,ea1]; rfl) (by rw [eb1,ea1]; rfl)
    (by rw [eb1,ea1]; rfl) (by rw [eb1,ea1]; rfl) body19ceFound
    (by unfold ProcessTools.OffGate; rw [pb1.rip]; decide)
    (fun space => ToolsTrace.direct pb1.toSite space 0x1190 0x1a05
      0xfffff78b rfl rfl rfl rfl (by decide)) (by decide)
    (by decide)
    (by decide)
  obtain ⟨a2,pa2,ea2⟩ := at1a05 h1.here.tracked
  obtain ⟨b2,pb2,eb2⟩ := at1a0c pa2
  obtain ⟨t2,h2⟩ := h1.put (ret := 0x1a14) path pb2
    (by change gpr b2 4 = _; rw [eb2,ea2]; rfl) (by rw [eb2,ea2]; rfl)
    (by rw [eb2,ea2]; rfl) (by rw [eb2,ea2]; rfl) body19ceFound
    (by unfold ProcessTools.OffGate; rw [pb2.rip]; decide)
    (fun space => ToolsTrace.direct pb2.toSite space 0x1190 0x1a14
      0xfffff77c rfl rfl rfl rfl (by decide)) (by decide)
    (by decide)
    (by change 8 + xs.length ≤ _; omega)
  obtain ⟨a3,pa3,ea3⟩ := at1a14 h2.here.tracked
  obtain ⟨b3,pb3,eb3⟩ := at1a1b pa3
  obtain ⟨t3,h3⟩ := h2.put (ret := 0x1a23) (Source.literal .arrow buf.image) pb3
    (by change gpr b3 4 = _; rw [eb3,ea3]; rfl) (by rw [eb3,ea3]; rfl)
    (by rw [eb3,ea3]; rfl) (by rw [eb3,ea3]; rfl) body19ceFound
    (by unfold ProcessTools.OffGate; rw [pb3.rip]; decide)
    (fun space => ToolsTrace.direct pb3.toSite space 0x1190 0x1a23
      0xfffff76d rfl rfl rfl rfl (by decide)) (by decide)
    (by change (literal "renamed " ++ xs).length < _; rw [List.length_append,firstSize]; omega)
    (by change (literal "renamed " ++ xs).length + 4 ≤ _; rw [List.length_append,firstSize]; omega)
  obtain ⟨a4,pa4,ea4⟩ := at1a23 h3.here.tracked
  obtain ⟨b4,pb4,eb4⟩ := at1a2a pa4
  have used : ((literal "renamed " ++ xs) ++ literal " -> ").length =
      8 + xs.length + 4 := by rw [List.length_append,List.length_append,firstSize,middleSize]
  change Part s t3 body19ce 0x1a23 ((literal "renamed " ++ xs) ++ literal " -> ") at h3
  have out := h3.finish tail last pb4 (by change gpr b4 4 = _; rw [eb4,ea4]; rfl)
    (by rw [eb4,ea4]; rfl) (by rw [eb4,ea4]; rfl) (by omega) (by omega) (by omega)
  simpa only [List.append_assoc] using out

end JobChannel.HTTPS.Agent.ProcessResults.Edit
