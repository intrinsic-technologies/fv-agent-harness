import Kernel.Proofs.DwordCompareWriteSites
import Kernel.Proofs.NanoTimeLoad
import Kernel.Proofs.FsRunProbe
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun.Create
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
  Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def subLoad32 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x2b :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (3+am.tail.length)) 4
  eval x _ :=
    let k := 3+am.tail.length
    let dst := Direct.Form.operandReg rex r
    let out := subSpec ((x.reg dst).setWidth 32) (memLoad x.ram (x.ea am k) 32)
    ⟨x.pc+BitVec.ofNat 64 k,x.put dst (out.1.setWidth 64),out.2.store x.flags,.none⟩

theorem subLoad32_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (subLoad32 rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 4 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  have len : (subLoad32 rex r am).bytes.length = k := by simp [subLoad32,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.sub_r_m_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact CpuInput.readable h guard)
  simp only [sc] at step
  let dst := Direct.Form.operandReg rex r
  let out := fun t : BusCpu => subSpec ((Operand.reg dst : Operand 32).read t)
    ((Operand.mem (am.addrAt s k) : Operand 32).read t)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_loadWriteOutputs s k dst out 0
    (BitVec.add s.RIP (BitVec.ofNat 64 k)),advancePC a.ready _,?_,?_,rfl,.memory "load"⟩
  · change (project s).put dst ((subSpec (((project s).reg dst).setWidth 32)
      (memLoad s.external (am.addrAt s k) 32)).1.setWidth 64) = _
    rw [rd,ea]; rfl
  · change (subSpec (((project s).reg dst).setWidth 32)
      (memLoad s.external (am.addrAt s k) 32)).2.store s.RFLAGS = _
    rw [rd,ea]; rfl

theorem subLoad32_local (rex r am) : Local (subLoad32 rex r am) := by
  apply Direct.Form.local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 32) g
  refine ⟨g,fun _ => ?_⟩
  simp only [subLoad32,View.ea,View.reg] at rd ⊢
  rw [rd]; rfl

theorem ip2027c2 : Site 0x2027c2 (subLoad32 0x41 0 (.base 14 (.d32 0x212970))) :=
  ⟨subLoad32_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    subLoad32_local _ _ _,by decide +kernel,by intro s t; rfl⟩

def pipeCount (m : Ram) (p : Fin 16) := memLoad m (delta p.val + 0x212970) 32

theorem pipeField (p : Fin 16) (off : Nat) (lo : 0x212960 ≤ off) (hi : off ≤ 0x212974) :
    Inside Inputs (delta p.val + bump off) 4 := by
  have hp := p.isLt
  rw [delta,bump_add]
  unfold Inside bump
  rw [addr_nat (by omega)]
  exact ⟨by omega,by omega,fun q l u => Workspace.input (.inl ⟨by omega,by omega⟩)⟩

theorem hasRoom (n : Addr) (used : BitVec 32) (fit : used.toNat ≤ 4096) :
    condHolds 6 (cmpSpec n ((4096#32 - used).setWidth 64)) =
      decide (used.toNat+n.toNat ≤ 4096) := by
  rw [PrepParams.cmp_jbe,BitVec.toNat_setWidth,BitVec.toNat_sub_of_le (BitVec.le_def.mpr fit)]
  change decide (n.toNat ≤ (4096 - used.toNat) % 2^64) = _
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases h : used.toNat + n.toNat ≤ 4096
  · rw [decide_eq_true (show n.toNat ≤ 4096 - used.toNat by omega),decide_eq_true h]
  · rw [decide_eq_false (show ¬ n.toNat ≤ 4096 - used.toNat by omega),decide_eq_false h]

structure Room (x : View) (p : Fin 16) (y : View) : Prop where
  pc : y.pc = if (pipeCount x.ram p).toNat + x.regs[3].toNat ≤ 4096 then 0x202856 else 0x2027d2
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

theorem room {x : View} (p : Fin 16) (pc : x.pc = 0x2027bd) (pipe : x.regs[14] = delta p.val)
    (fit : (pipeCount x.ram p).toNat ≤ 4096) : Cert 4 x (Room x p) := by
  apply Cert.atPc pc
  slot_step ip2027bd with []
  slot_step ip2027c2 with [subLoad32,pipe]
  · exact pipeField p 0x212970 (by decide) (by decide)
  slot_step ip2027c9 with []
  refine Cert.jcc32 ip2027cc 0x202856 0x2027d2 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,rfl⟩
  · rw [StatusFlags.ofRFLAGS_store]
    change (if condHolds 6 (cmpSpec x.regs[3] ((4096#32 - pipeCount x.ram p).setWidth 64))
      then 0x202856#64 else 0x2027d2#64) = _
    simp only [hasRoom _ _ fit,decide_eq_true_eq]
    rfl
  intro j hj free
  have ne : 0 ≠ j := fun e => free (by simp [e])
  simp [ne]

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
