import Kernel.Proofs.HighCertLogical
import Kernel.Proofs.HighCertSites
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.UserProcess X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def Writable (p : Addr) := SlotModel.Workspace p ∨ Direct.HighCert.Dma p
abbrev Store := Direct.HighCert.Region Writable
abbrev Read := Direct.HighCert.Read

theorem Writable.readable {p : Addr} (h : Writable p) : Direct.HighCert.Readable p := by
  rcases h with h | h
  · exact .inl h.input
  · exact .inr (.inr (.inl h))

def Allowed (m : Ram) : Write → Prop
  | .none => True
  | .store (n := n) p _ => ∃ a, Store m a p (n/8)

structure Input [Bindings] (s : BusCpu) : Prop where
  toCpuInput : Schedule.Input s
  root : HighRoot s.external.ram s.CR3
  tables : BootPT.Ready s.external.ram

def Mapped (s : BusCpu) := HighRoot s.external.ram s.CR3 ∧ BootPT.Ready s.external.ram

def Verified (op : Form) : Prop :=
  ∀ [inst : Bindings] (tick : Addr), ReadsTime inst tick →
    ∀ (s : BusCpu), Input s → s.VMX_Operation_Mode = .Outside_VMX_Operation →
    Encoded s.RIP op.bytes → op.guard (project s) →
    let d := op.eval (project s) (sampleAt s op.bytes.length tick)
    Allowed s.external.ram d.write ∧ ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = op.book (eraseBus s) ∧ Realizes s t d

structure Site (D : Addr → Prop) (pc : Addr) (op : Form) : Prop where
  checked : Verified op
  stable : Direct.HighCert.Local D op
  bytes : Encoded pc op.bytes
  trace : BootPair.TraceStable op
  present : Direct.HighCert.LocalPresent op

theorem Input.mapped [Bindings] {s : BusCpu} (h : Input s) : Mapped s := ⟨h.root,h.tables⟩

theorem logicalRead [Bindings] (s : BusCpu) (h : DataModel.DataReady s) (seg : Segment)
    (off lin : Addr) (hseg : SegAccess seg off lin) (n : Nat)
    (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (p : Addr) (root : Mapped s)
    (hr : Read s.external.ram lin p (n/8)) :
    (Logical_Mem_Read seg off n .Memory_Read .Normal_Alignment false).run s =
      (.ok ((Operand.mem p : Operand n).read s), dataAccess s "load") := by
  rcases hr.mapping with high | ⟨rfl,low⟩
  · rw [show (Operand.mem p : Operand n).read s = memLoad s.external.ram p n from high.load _]
    exact logical_read high h root.1 root.2 hseg (by omega) hr.present _ (.inl rfl) _
      (AlignmentOk.normal _ _)
  · exact logicalMemRead_run_seg s h seg off _ hseg n hn _ (.inl rfl)
      low.1 ⟨low.2.1,hr.present⟩

theorem logicalWrite [Bindings] (s : BusCpu) (h : DataModel.DataReady s) (seg : Segment)
    (off lin : Addr) (hseg : SegAccess seg off lin) (n : Nat)
    (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (v : BitVec n) (p : Addr)
    (root : Mapped s) (hw : Store s.external.ram lin p (n/8)) :
    (Logical_Mem_Write (size := n) seg off v .Normal_Alignment false false
      .Memory_Type_Unknown false).run s =
      (.ok (), (Operand.mem p : Operand n).write (dataAccess s "store") v) := by
  rcases hw.mapping with high | ⟨rfl,low⟩
  · exact logical_write high h root.1 root.2 hseg (by omega) v hw.present _
      (AlignmentOk.normal _ _)
  · exact logicalMemWrite_run_seg s h seg off _ hseg n hn v low.1 ⟨low.2.1,hw.present⟩

slot_rule HighCert.mov_m8_r8_form
slot_rule HighCert.movzx_r_m8_form
slot_rule HighCert.mov_m_imm32_form
slot_rule HighCert.mov_r_m_form
slot_rule HighCert.mov_m_r_form

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
slot_rule IRQ.Library.Kernel.Proofs.Direct.HighCert.mov_m8_r8_step
slot_rule IRQ.Library.Kernel.Proofs.Direct.HighCert.movzx_r_m8_step_data
slot_rule IRQ.Library.Kernel.Proofs.Direct.HighCert.mov_m64_imm32_step
slot_rule IRQ.Library.Kernel.Proofs.Direct.HighCert.mov_r_m_step_data
slot_rule IRQ.Library.Kernel.Proofs.Direct.HighCert.mov_m_r_step
end Kernel.Proofs.Direct.SlotModel
