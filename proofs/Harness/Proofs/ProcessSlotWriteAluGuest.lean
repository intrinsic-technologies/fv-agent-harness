import Harness.Proofs.ProcessSlotWriteAluSpec
import X86Proofs.Instructions.Add.Generated.MR.Step
import X86Proofs.Instructions.Sub.Generated.MR.Step
import X86Proofs.Instructions.Inc.Generated.M.Step

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Proofs.Direct.UserStepBus (WriteAlu)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

theorem writeAluGuest {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {s t : Virtual.Cpu home live} (op : WriteAlu) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (ready : @Harness.Spec.Controller.SlotReadyToStep guest _ _ s)
    (code : CodeAt s (op.bytes rex am))
    (pre : DataRmwPre s.RIP (fun u => am.addr u (offsetBy s.RIP (3 + am.tail.length))) 8 s)
    (gstep : stepTo s t) :
    let next := offsetBy s.RIP (3 + am.tail.length)
    let a := am.addr s next
    let out := op.result rex s (memLoad s.external a 64)
    t.RIP = next ∧ t.GPR = s.GPR ∧ t.ZMM = s.ZMM ∧ t.MXCSR = s.MXCSR ∧
      t.RFLAGS = out.2.store s.RFLAGS ∧ t.external = memStore s.external a out.1 := by
  intro next a out
  have h := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  have hc := codeIn_guest code
  have low : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit (Virtual.Slot home live) := by
    have := am.tail_length_le
    have le := hc.below (by cases op <;> simp [WriteAlu.bytes])
      (by cases op <;> simp [WriteAlu.bytes] <;> omega)
    cases op <;> simp only [WriteAlu.bytes,List.length_cons] at le <;> omega
  have hr := hrex.rexPrefix
  have pref : ∀ b ∈ [rex], ScanPrefix b := by simpa using hr.scanPrefix
  have ctx := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have size : (scanContext s.DS (PrefixSegments.ofState s) [rex]).operand_size = 64 := by
    rw [ctx]; exact hrex.operand_size s.DS
  have hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) [rex]) am := by
    rw [ctx]; exact (AddrContext.rex _ _ am hx hb).toSeg
  have noSeg : (rexContext s.DS rex.toBitVec).seg_prefix_present = false := rfl
  have run : stepTo s (afterStep s (3 + am.tail.length)
      (fun z => writeRmwOutputs z a out 0 next)) := by
    unfold out
    cases op with
    | add reg =>
      have st := add_m_r_step s h [rex] pref (by simp) 64 (.inl rfl) size
        (by rw [ctx]; rfl) (by rw [ctx]; rfl) (by rw [ctx]; rfl) reg am hv hctx
        hc.bytesAt low (by rw [ctx]; exact pre.write) (by rw [ctx]; exact pre.rmw)
      simp only [ctx, segAddr_of_not noSeg, afterStep, Operand.read_afterFetches, Operand.read_beforeFetch] at st
      simp only [stepTo, afterStep, WriteAlu.result]
      exact st
    | sub reg =>
      have st := sub_m_r_step s h [rex] pref (by simp) 64 (.inl rfl) size
        (by rw [ctx]; rfl) (by rw [ctx]; rfl) (by rw [ctx]; rfl) reg am hv hctx
        hc.bytesAt low (by rw [ctx]; exact pre.write) (by rw [ctx]; exact pre.rmw)
      simp only [ctx, segAddr_of_not noSeg, afterStep, Operand.read_afterFetches, Operand.read_beforeFetch] at st
      simp only [stepTo, afterStep, WriteAlu.result]
      exact st
    | inc =>
      have st := inc_m_step s h [rex] pref (by simp) 64 (.inl rfl) size
        (by rw [ctx]; rfl) (by rw [ctx]; rfl) (by rw [ctx]; rfl) am hv hctx
        hc.bytesAt low (by rw [ctx]; exact pre.write) (by rw [ctx]; exact pre.rmw)
      simp only [ctx, segAddr_of_not noSeg, afterStep, Operand.read_afterFetches, Operand.read_beforeFetch,
        afterFetches_RFLAGS, beforeFetch_RFLAGS] at st
      simp only [stepTo, afterStep, WriteAlu.result]
      exact st
  unfold stepTo at run gstep
  have same := run.symm.trans gstep
  simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at same
  subst t
  exact ⟨afterStep_rmw_rip h _ a (fun _ => out) 0 next,rfl,rfl,rfl,rfl,rfl⟩

section
variable {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ] {known : Nat → Bool}
  {s : X86.State σ} {u : X86.State τ}

private theorem writeAluSource (r : RegAgree known s u) (rex : UInt8) (reg : BitVec 3) :
    (Operand.reg (n := 64) (gprNumber 0 (rexR rex.toBitVec) reg)).read s =
    (Operand.reg (n := 64) (gprNumber 0 (rexR rex.toBitVec) reg)).read u := by
  simp only [Operand.read_reg64, gprIndex, Fin.getElem_fin]
  exact r.gpr ⟨_,gprNumber_zero_lt (rexR rex.toBitVec) reg⟩

theorem RegAgree.writeAluWord (r : RegAgree known s u) (op : WriteAlu) (rex : UInt8)
    (x : BitVec 64) : (op.result rex s x).1 = (op.result rex u x).1 := by
  cases op with
  | inc => rfl
  | add reg | sub reg => simp only [WriteAlu.result, writeAluSource r]

omit [PhysicalMemory σ] [PhysicalMemory τ] in
theorem RegAgree.writeAluStoredFlags (r : RegAgree known s u) (op : WriteAlu)
    (a b : StatusFlags) (i : Nat) (hit : Tracked (writeAluAfter op known) i)
    (carry : (op = .inc → known 0 = true) → a.CF = b.CF)
    (rest : {a with CF := false} = {b with CF := false}) :
    (a.store s.RFLAGS).getLsbD i = (b.store u.RFLAGS).getLsbD i := by
  obtain ⟨bit,mask⟩ := hit
  by_cases d : i = 10
  · subst i
    rw [StatusFlags.getLsbD_store a _ 10 (by decide), StatusFlags.getLsbD_store b _ 10 (by decide)]
    exact r.flags 10 ⟨bit,mask⟩
  have eq (f : StatusFlags → Bool) (same : f a = f b) :
      f (StatusFlags.ofRFLAGS (a.store s.RFLAGS)) =
      f (StatusFlags.ofRFLAGS (b.store u.RFLAGS)) := by
    rw [StatusFlags.ofRFLAGS_store,StatusFlags.ofRFLAGS_store,same]
  simp only [flagBits, List.mem_cons, List.mem_nil_iff, or_false] at bit
  rcases bit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eq StatusFlags.CF (carry (by intro e; subst op; exact mask))
  · have e := congrArg StatusFlags.PF rest
    exact eq StatusFlags.PF e
  · have e := congrArg StatusFlags.AF rest
    exact eq StatusFlags.AF e
  · have e := congrArg StatusFlags.ZF rest
    exact eq StatusFlags.ZF e
  · have e := congrArg StatusFlags.SF rest
    exact eq StatusFlags.SF e
  · exact absurd rfl d
  · have e := congrArg StatusFlags.OF rest
    exact eq StatusFlags.OF e

theorem RegAgree.writeAluFlags (r : RegAgree known s u) (op : WriteAlu) (rex : UInt8)
    (x : BitVec 64) (i : Nat) (hit : Tracked (writeAluAfter op known) i) :
    ((op.result rex s x).2.store s.RFLAGS).getLsbD i =
    ((op.result rex u x).2.store u.RFLAGS).getLsbD i := by
  apply r.writeAluStoredFlags op _ _ i hit
  · intro knownCarry
    cases op with
    | inc => exact r.flags 0 ⟨by simp [flagBits],knownCarry rfl⟩
    | add reg | sub reg => simp only [WriteAlu.result, writeAluSource r]
  · cases op with
    | inc => rfl
    | add reg | sub reg => simp only [WriteAlu.result, writeAluSource r]

end

end Harness.Proofs.ProcessSlotTransport
