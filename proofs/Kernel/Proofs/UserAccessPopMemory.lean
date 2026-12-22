import Kernel.Proofs.UserAccessPopStore
import Kernel.Proofs.UserAccessStackDecode
import Kernel.Proofs.UserInstrAddress

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false
set_option pp.maxSteps 370

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {n : Nat}
  {c : Instruction_Context} {ip : Addr}

private def storeForm (c : Instruction_Context) (width : Int) (seg : Segment)
    (addr next : Addr) (base : Bool) : UserInstr.Prefix.SM Unit := do
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  modify ({ · with Next_IP := next })
  popStore width c.address_size seg addr base

omit inst in
private theorem popNext (low : ip.toNat < 2^46) (k : Nat) (le : k ≤ 5) :
    UserInstr.Canonical (ip + 2#64 + BitVec.ofNat 64 k) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact UserInstr.Canonical.next low (by omega)

theorem popMemory (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (low : ip.toNat < 2^46)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    StackStep i s n (Instructions.POP_MEMv (ip + 2#64) c mod rm) := by
  obtain ⟨w,size,eq⟩ := stackSize legacy.1.1.1
  unfold Instructions.POP_MEMv
  unfold stackWidth at eq
  dsimp only
  rw [eq]
  obtain ⟨r,j,f,ok,ea⟩ := d.address legacy n (ip + 2#64) mod rm 1 hm
  cases r with
  | error e =>
    exact .inl ⟨e,j,.inl (f e rfl),fun z hz => specM_bind_run_error _ _ (ea z hz)⟩
  | ok value =>
    obtain ⟨off,seg,next,rip,base⟩ := value
    obtain ⟨which,k,le,adv⟩ := ok _ _ _ _ _ rfl
    have can : UserInstr.Canonical next := adv.symm ▸ popNext low k le
    obtain ⟨addr,hr⟩ : ∃ addr, Handle_RIP_Relative_Address c.address_size rip off next = .ok addr := by
      rcases legacy.address with sz|sz <;> rw [sz]
      · exact ⟨_,handleRIPRelativeAddress32_run _ _ _⟩
      · exact ⟨_,handleRIPRelativeAddress64_run _ _ _⟩
    have form : StackForm i (afterFetches s j) next (storeForm c w seg addr next base) := by
      have h := ((d.stackReady extra).after j).next next
      refine StackForm.ofRun c.lock_prefix_present ?_ (h.popStore size legacy.address seg addr base
        (extra.segment d legacy which))
      intro z _
      unfold storeForm
      cases c.lock_prefix_present <;> rfl
    refine (StackStep.form can form).lift ?_
    intro z hz
    spec_bind_with (ea z hz)
    spec_bind_with (liftM_run_of_ok hr _)
    unfold storeForm popStore
    dsimp only
    rfl

end Kernel.Proofs.Direct.UserAccess
