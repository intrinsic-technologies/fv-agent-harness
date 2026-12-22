import Harness.Proofs.ProcessSlotWriteAlu32Spec
import Kernel.Proofs.WriteAlu32Prefix
import Harness.Proofs.ProcessSlotWriteAluGuest

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Proofs.Direct.UserStepBus (WriteAlu)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

theorem writeAlu32Guest {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {s t : Virtual.Cpu home live} (op : WriteAlu) (rex : Option UInt8)
    (hrex : RexNoWPrefix (rex.getD 0x40).toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX (rex.getD 0x40).toBitVec = am.rexX) (hb : rexB (rex.getD 0x40).toBitVec = am.rexB)
    (ready : @Harness.Spec.Controller.SlotReadyToStep guest _ _ s)
    (code : CodeAt s (op.bytes32 rex am))
    (pre : DataRmwPre s.RIP (fun u => am.addr u (offsetBy s.RIP (rex.toList.length + 2 + am.tail.length))) 4 s)
    (gstep : stepTo s t) :
    let next := offsetBy s.RIP (rex.toList.length + 2 + am.tail.length)
    let a := am.addr s next
    let out := op.result32 rex s (memLoad s.external a 32)
    t.RIP = next ∧ t.GPR = s.GPR ∧ t.ZMM = s.ZMM ∧ t.MXCSR = s.MXCSR ∧
      t.RFLAGS = out.2.store s.RFLAGS ∧ t.external = memStore s.external a out.1 := by
  intro next a out
  have h := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  have hc := codeIn_guest code
  obtain ⟨pref,short,size,addr,hr,hl,r4,r3,ctx⟩ :=
    WriteAlu.prefix32 s.DS (PrefixSegments.ofState s) rex hrex am hx hb
  have low : s.RIP.toNat + (rex.toList.length + 2 + am.tail.length) ≤
      memoryLimit (Virtual.Slot home live) := by
    have := am.tail_length_le
    have le := hc.below (by cases op <;> simp [WriteAlu.bytes32] <;> omega)
      (by cases op <;> simp [WriteAlu.bytes32] <;> omega)
    cases op <;> simp only [WriteAlu.bytes32,List.length_append,List.length_cons] at le <;> omega
  have run : stepTo s (afterStep s (rex.toList.length + 2 + am.tail.length)
      (fun z => writeRmwOutputs z a out 0 next)) := by
    unfold out
    cases op with
    | add reg =>
      have st := add_m_r_step s h rex.toList pref (by omega) 32 (.inr rfl) size
        addr hr hl reg am hv ctx.toSeg hc.bytesAt low
        (by rw [segAddr_of_not ctx.seg]; exact pre.write)
        (by rw [segAddr_of_not ctx.seg]; exact pre.rmw)
      simp only [segAddr_of_not ctx.seg,r4,r3, afterStep, Operand.read_afterFetches, Operand.read_beforeFetch] at st
      simp only [stepTo, afterStep, WriteAlu.result32]
      exact st
    | sub reg =>
      have st := sub_m_r_step s h rex.toList pref (by omega) 32 (.inr rfl) size
        addr hr hl reg am hv ctx.toSeg hc.bytesAt low
        (by rw [segAddr_of_not ctx.seg]; exact pre.write)
        (by rw [segAddr_of_not ctx.seg]; exact pre.rmw)
      simp only [segAddr_of_not ctx.seg,r4,r3, afterStep, Operand.read_afterFetches, Operand.read_beforeFetch] at st
      simp only [stepTo, afterStep, WriteAlu.result32]
      exact st
    | inc =>
      have st := inc_m_step s h rex.toList pref (by omega) 32 (.inr rfl) size
        addr hr hl am hv ctx.toSeg hc.bytesAt low
        (by rw [segAddr_of_not ctx.seg]; exact pre.write)
        (by rw [segAddr_of_not ctx.seg]; exact pre.rmw)
      simp only [segAddr_of_not ctx.seg, afterStep, Operand.read_afterFetches, Operand.read_beforeFetch,
        afterFetches_RFLAGS, beforeFetch_RFLAGS] at st
      simp only [stepTo, afterStep, WriteAlu.result32]
      exact st
  unfold stepTo at run gstep
  have same := run.symm.trans gstep
  simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at same
  subst t
  exact ⟨afterStep_rmw_rip h _ a (fun _ => out) 0 next,rfl,rfl,rfl,rfl,rfl⟩

section
variable {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ] {known : Nat → Bool}
  {s : X86.State σ} {u : X86.State τ}

private theorem writeAlu32Source (r : RegAgree known s u) (rex : Option UInt8) (reg : BitVec 3) :
    (Operand.reg (n := 32) (gprNumber 0 (rexR (rex.getD 0x40).toBitVec) reg)).read s =
    (Operand.reg (n := 32) (gprNumber 0 (rexR (rex.getD 0x40).toBitVec) reg)).read u := by
  simp only [Operand.read_reg32, gprIndex, Fin.getElem_fin]
  rw [r.gpr ⟨_,gprNumber_zero_lt (rexR (rex.getD 0x40).toBitVec) reg⟩]

theorem RegAgree.writeAlu32Word (r : RegAgree known s u) (op : WriteAlu) (rex : Option UInt8)
    (x : BitVec 32) : (op.result32 rex s x).1 = (op.result32 rex u x).1 := by
  cases op with
  | inc => rfl
  | add reg | sub reg => simp only [WriteAlu.result32, writeAlu32Source r]

theorem RegAgree.writeAlu32Flags (r : RegAgree known s u) (op : WriteAlu) (rex : Option UInt8)
    (x : BitVec 32) (i : Nat) (hit : Tracked (writeAluAfter op known) i) :
    ((op.result32 rex s x).2.store s.RFLAGS).getLsbD i =
    ((op.result32 rex u x).2.store u.RFLAGS).getLsbD i := by
  apply r.writeAluStoredFlags op _ _ i hit
  · intro knownCarry
    cases op with
    | inc => exact r.flags 0 ⟨by simp [flagBits],knownCarry rfl⟩
    | add reg | sub reg => simp only [WriteAlu.result32, writeAlu32Source r]
  · cases op with
    | inc => rfl
    | add reg | sub reg => simp only [WriteAlu.result32, writeAlu32Source r]

end

end Harness.Proofs.ProcessSlotTransport
