import Kernel.Proofs.PrepRamUserInstrTransfer
import Kernel.Proofs.UserInstrAddress
import Kernel.Proofs.UserInstrImmByte
import Kernel.Proofs.UserInstrOperandState
import X86Proofs.Instructions.Xlat.Generated.Table.Decode

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {i : Fin 16} {s : BusCpu} {a : Int} {seg : Segment}

def tableOffset (a : Int) (s : BusCpu) : Addr :=
  ((Runtime.BitSlice.get s.GPR[gprIndex 3] 0 a) +
    (s.GPR[gprIndex 0].setWidth 8).setWidth a.toNat).setWidth 64

theorem writeAL (s : BusCpu) (i : Fin 16) (b : BitVec 8) : Iteration i s (AL_write b) := by
  have h := unchanged s i
  refine ⟨.ok (),(initial s).acc b,⟨h.allowed,h.flags,h.stores⟩,?_⟩
  intro z v
  rw [alWrite_run]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

variable [inst : Bindings]

theorem xlatHead (s : BusCpu) (ha : AddressSize a) (seg : Segment) :
    (Instructions.Operations.XLAT a seg).run s =
      (Logical_Mem_Read seg (tableOffset a s) 8 .Memory_Read .Normal_Alignment false >>=
        AL_write).run s := by
  have lo : ((8 : Int).toNat : Int) ≤ a := by rcases ha with rfl | rfl <;> decide
  have hi : (a.toNat : Int) ≤ 64 := by rcases ha with rfl | rfl <;> decide
  unfold Instructions.Operations.XLAT
  simp only [assert_of_true ha.valid,pure_bind,
    stdZeroExtend_eq_pure (n := 8) (target := a) _ lo,
    stdZeroExtend_eq_pure (n := a) (target := 64) _ hi]
  rw [specM_bind_run _ _ (rbx_run s),specM_bind_run _ _ (al_run s)]
  rfl

theorem xlatStep {addr : Addr} (hw : UserState.Hardware inst i s)
    (holes : Holes s.external.ram) (backed : UserRun.SlotBacked s.external.ram i)
    (ha : AddressSize a) (hs : SegmentOK seg (tableOffset a s) addr) :
    Iteration i s (Instructions.Operations.XLAT a seg) := by
  refine Iteration.congr ?_ (Iteration.load hw holes backed hs (n := 8) (.inl rfl)
    AL_write (writeAL _ i))
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact xlatHead _ ha seg

variable {c : Instruction_Context} {ip : Addr} {n j : Nat} {keep : Bool}

theorem xlat (op : Opcode i s false c ip 0xd7 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have form (z : BusCpu) (v : Prefix.Variant i s z) :
      (decoder false ip c).run (afterFetches z n) =
        some ((Instructions.XLAT (ip + 1#64) c).run (afterFetches z j)) := by
    have m := d.mode.after v j
    change (Decode_Legacy_0 ip c).run _ = _
    rw [decodeLegacy0_run_of_opcodeD7 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m,
      decodeLegacy0OpcodeD7_run_of_xlat _ _ _ m (features d.hardware.machine.env _)]
    rfl
  obtain ⟨r,k,fault,ok,run⟩ := d.address op.legacy j (ip + 1#64) 0 0 1 (by decide)
  cases r with
  | error e =>
    refine op.fetchError d k (fault e rfl) ?_
    intro z v
    rw [form z v]
    unfold Instructions.XLAT
    rw [specM_bind_run_error _ _ (run z v)]
  | ok value =>
    obtain ⟨off,segment,next,rip,rsp⟩ := value
    cases lock : c.lock_prefix_present with
    | true =>
      refine op.locked d k ?_
      intro z v
      rw [form z v]
      unfold Instructions.XLAT
      rw [specM_bind_run _ _ (run z v),lock]
      rfl
    | false =>
      have ha : AddressSize c.address_size := op.legacy.2.2.symm ▸ addressSize c
      obtain ⟨addr,hs⟩ := extra.segment d op.legacy (ok off segment next rip rsp rfl).1
        (tableOffset c.address_size s)
      have hw := entry_hardware d.hardware k (ip + 1) s.Repeat_String_Operation
      refine liftIteration op d (Canonical.next (k := 1) (op.low d) (by decide)) (k := k)
        (xlatStep hw d.memory.holes (d.memory.slots i) ha hs) ?_
      intro z v
      rw [form z v]
      unfold Instructions.XLAT
      rw [specM_bind_run _ _ (run z v),lock]
      rfl

end Kernel.Proofs.Direct.UserInstr.Strings
