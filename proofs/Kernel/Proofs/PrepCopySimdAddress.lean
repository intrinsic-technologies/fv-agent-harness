import Kernel.Proofs.PrepCopySimdMod
import Kernel.Proofs.UserAccessChain
import X86Proofs.Core.Xmm
import X86Proofs.Core.Fpu
import X86Proofs.Step.Address
import X86Proofs.Step.Sse

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

namespace FxMove
variable {op : Opcode i s true c ip x n j keep}
  {seg : Segment} {next off a pa : Addr} {m : BitVec 2} {rm : BitVec 3}

theorem Selected.address (d : DecoderState inst i s) (hm : m ≠ 3)
    {f : Prefix.AddressResult → Fx.Action Unit}
    (cont : ∀ off seg next rip rsp l, Canonical next →
      (seg = effSegment c s.DS ∨ seg = effSegment c s.SS) →
      Selected op l (f (off,seg,next,rip,rsp))) :
    Selected op k (Effective_Address c.address_size c m rm 1 (BitVec.add ip 2#64) >>= f) := by
  intro decode
  obtain ⟨r,l,fail,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) m rm 1 hm
  cases r with
  | error e =>
    obtain ⟨info,rfl,vec⟩ := fail e rfl
    refine (FullReplay.fault d.ready l info (vec.imp_right Or.inl) ?_).path
    intro z v
    apply op.error v
    rw [decode z v]
    exact congrArg some (specM_bind_run_error _ f (run z v))
  | ok val =>
    obtain ⟨off,seg,next,rip,rsp⟩ := val
    obtain ⟨which,p,bound,adv⟩ := ok off seg next rip rsp rfl
    have canon : Canonical next := by
      rw [adv]
      change Canonical (ip + BitVec.ofNat 64 2 + BitVec.ofNat 64 p)
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact Canonical.next (op.low d) (by omega)
    apply cont off seg next rip rsp l canon which
    intro z v
    exact (decode z v).trans (congrArg some (specM_bind_run _ f (run z v)))

theorem Selected.relative (d : DecoderState inst i s) (extra : OperandState s)
    (which : seg = effSegment c s.DS ∨ seg = effSegment c s.SS)
    {rip : Bool} {f : Addr → Fx.Action Unit}
    (cont : ∀ a pa, UserAccess.SegmentOK seg a pa → Selected op k (f a)) :
    Selected op k (liftM (Handle_RIP_Relative_Address c.address_size rip off next) >>= f) := by
  have good : ∃ a, Handle_RIP_Relative_Address c.address_size rip off next = .ok a := by
    rcases op.legacy.address with sz|sz <;> rw [sz]
    · exact ⟨_,handleRIPRelativeAddress32_run rip off next⟩
    · exact ⟨_,handleRIPRelativeAddress64_run rip off next⟩
  obtain ⟨a,rel⟩ := good
  obtain ⟨pa,hs⟩ := extra.segment d op.legacy which a
  intro decode
  apply cont a pa hs
  intro z v
  exact (decode z v).trans
    (congrArg some (specM_bind_run _ f (liftM_run_of_ok rel (afterFetches z k))))

theorem Selected.step {α : Type} {act : Fx.Action α} {f : α → Fx.Action Unit}
    (value : α)
    (run : ∀ z, Prefix.Variant i s z →
      act.run (afterFetches z k) = (.ok value,afterFetches z k))
    (cont : Selected op k (f value)) : Selected op k (act >>= f) := by
  intro decode
  apply cont
  intro z v
  exact (decode z v).trans (congrArg some (specM_bind_run _ f (run z v)))

theorem Selected.xmm (d : DecoderState inst i s) (r : BitVec 5) (size : Int)
    (lo : 0 ≤ size) (hi : size ≤ 128) {f : BitVec size.toNat → Fx.Action Unit}
    (cont : ∀ v, Selected op k (f v)) : Selected op k (Read_XMM r size >>= f) := by
  refine Selected.step (s.ZMM[xmmIndex r].setWidth size.toNat) ?_ (cont _)
  intro z v
  rw [readXMM_run _ _ _ lo hi (d.mode.after v k)]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem Selected.mmx (r : BitVec 3) {f : BitVec 64 → Fx.Action Unit}
    (cont : ∀ v, Selected op k (f v)) : Selected op k (Read_MMX r >>= f) := by
  refine Selected.step (s.FP87[fprIndex r].setWidth 64) ?_ (cont _)
  intro z v
  rw [readMMX_run]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem Selected.branch (d : DecoderState inst i s) (p : Prop) [Decidable p]
    {act : Fx.Action Unit} (cont : Selected op k act) :
    Selected op k (if p then liftM Report_Invalid_Opcode else act) := by
  split
  · exact reg op d (Fx.Sets.invalid _)
  · exact cont

theorem Selected.cr0 (d : DecoderState inst i s) {act : Fx.Action Unit}
    (cont : Selected op k act) :
    Selected op k (do
      if ((← CR0.EM) == 1#1) then liftM Report_Invalid_Opcode
      if ((← CR0.TS) == 1#1) then liftM Report_Not_Available_Exception
      act) := by
  have ok (z : BusCpu) (v : Prefix.Variant i s z) :
      Prelude.CR0.SSEEnabled (afterFetches z k).CR0 := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    change Prelude.CR0.SSEEnabled s.CR0
    rw [d.hardware.machine.cr0]
    exact ⟨rfl,rfl⟩
  intro decode
  apply cont
  intro z v
  rw [decode z v]
  apply congrArg some
  spec_bind_with (cr0EM_run_of_cr0 (ok z v))
  spec_bind_with (cr0TS_run_of_cr0 (ok z v))
  rfl

theorem Selected.cr4 (d : DecoderState inst i s) {act : Fx.Action Unit}
    (cont : Selected op k act) :
    Selected op k (do
      if ((← CR4.OSFXSR) == 0#1) then liftM Report_Invalid_Opcode
      act) := by
  refine Selected.step (CR4_Type.OSFXSR s.CR4) ?_ (Selected.branch d _ cont)
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

end FxMove
end Kernel.Proofs.Direct.UserInstr
