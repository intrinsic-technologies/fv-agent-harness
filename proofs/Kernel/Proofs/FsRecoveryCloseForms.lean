import Kernel.Proofs.NetRunStores
import Kernel.Proofs.UserAllocRunCount
import Kernel.Proofs.EntryRestoreStageRead
import Kernel.Proofs.SlotModelCertificate

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
  Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def storeImm16X (rex : UInt8) (am : AddrMode) (v : BitVec 16) : Form where
  bytes := 0x66 :: rex :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 16 v)
  book := record (6+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (6+am.tail.length)) 2
  eval x _ :=
    let k := 6+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 16)⟩

theorem storeImm16X_ok (rex : UInt8) (am : AddrMode) (v : BitVec 16)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (storeImm16X rex am v) := by
  intro inst _ _ s h _ hc g
  let k := 6+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 2 from g)
  have len : (storeImm16X rex am v).bytes.length = k := by
    simp [storeImm16X,k]; omega
  have sc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_m16_imm16_prefix_step s a [0x66,rex]
    (by simp [scanPrefix_66,hr.rexPrefix.scanPrefix]) (by simp)
    (by rw [sc]; exact hr.operand_size_osz s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.oszRex _ _ am hx hb).toSeg) v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
  simp only [sc] at step
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 16)).bus s.external = _
  rw [ea]; rfl

theorem storeImm16X_local (rex am v) : Local (storeImm16X rex am v) :=
  Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def decMem32 (am : AddrMode) : Form where
  bytes := 0xff :: am.modrm 1 :: am.tail
  book := record (2+am.tail.length) (.rmw 0) (fun _ => false)
  guard x := Inside Workspace (x.ea am (2+am.tail.length)) 4
  eval x _ :=
    let k := 2+am.tail.length
    let a := x.ea am k
    let out := decSpec (StatusFlags.ofRFLAGS x.flags) (memLoad x.ram a 32)
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem decMem32_ok (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (decMem32 am) := by
  intro inst _ _ s h _ hc g
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 4 from g)
  have len : (decMem32 am).bytes.length = k := by simp [decMem32,k]; omega
  have step := IRQ.Library.X86Proofs.dec_m_step s a [] (by simp) (by decide) 32 (.inr rfl)
    rfl rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (h.writable guard) (h.writable guard).mem
  let addr := am.addrAt s k
  let out := fun t : BusCpu => decSpec (StatusFlags.ofRFLAGS t.RFLAGS)
    ((Operand.mem addr : Operand 32).read t)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  refine ⟨g,_,step,rfl,fixedPart_afterStep_rmw s k addr out 0 _,advancePC a.ready _,rfl,?_,?_,.rmw⟩
  · change (decSpec (StatusFlags.ofRFLAGS s.RFLAGS)
      (memLoad s.external (am.addrAt s k) 32)).2.store s.RFLAGS = _
    rw [rd,ea]; rfl
  · refine Eq.trans (afterStep_rmw_external s k addr out 0 _) ?_
    apply Eq.trans (bus_write _ _ _)
    change (Write.store (am.addrAt s k) (decSpec (StatusFlags.ofRFLAGS s.RFLAGS)
      (memLoad s.external (am.addrAt s k) 32)).1).bus s.external = _
    rw [rd,ea]; rfl

theorem decMem32_local (am) : Local (decMem32 am) := by
  apply Direct.Form.local_of_mem
  intro x m h g
  have guard : Inside Workspace (x.ea am (2+am.tail.length)) 4 := g
  have rd := h.load (a := x.ea am (2+am.tail.length)) (n := 32) (guard.mono fun _ => Workspace.input)
  refine ⟨g,fun _ => ?_⟩
  simp only [decMem32]
  erw [rd]; rfl

def orLoad32 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x0b :: am.modrm r :: am.tail
  book s :=
    let t := record (2+am.tail.length) .load (fun _ => false) s
    {t with oracle := oracleSkip t.oracle 1}
  guard x := Inside Inputs (x.ea am (2+am.tail.length)) 4
  eval x q :=
    let k := 2+am.tail.length
    let dst := gprNumber 0 0 r
    let v := memLoad x.ram (x.ea am k) 32
    let out := orSpec (oracleBit (oracleSkip q.oracle 464)) ((x.reg dst).setWidth 32) v
    ⟨x.pc+BitVec.ofNat 64 k,x.put dst (out.1.setWidth 64),out.2.store x.flags,.none⟩

theorem orLoad32_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (orLoad32 r am) := by
  intro inst tick _ s h _ hc g
  let k := 2 + am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 4 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  have len : (orLoad32 r am).bytes.length = k := by simp [orLoad32,k]; omega
  have step := IRQ.Library.X86Proofs.or_r_m_step_data s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.readable guard)
  let dst := gprNumber 0 0 r
  let out := fun t : BusCpu => orSpec (oracleBit (dataAccess t "load").oracle) ((Operand.reg dst : Operand 32).read t)
    ((Operand.mem (am.addrAt s k) : Operand 32).read t)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_loadWriteOutputs s k dst out 1
    (BitVec.add s.RIP (BitVec.ofNat 64 k)),advancePC a.ready _,?_,?_,rfl,.memory "load"⟩
  · change (project s).put dst ((orSpec (oracleBit (oracleSkip (sampleAt s k tick).oracle 464)) (((project s).reg dst).setWidth 32)
      (memLoad s.external (am.addrAt s k) 32)).1.setWidth 64) = _
    rw [rd,ea,len]; rfl
  · change (orSpec (oracleBit (oracleSkip (sampleAt s k tick).oracle 464)) (((project s).reg dst).setWidth 32)
      (memLoad s.external (am.addrAt s k) 32)).2.store s.RFLAGS = _
    rw [rd,ea,len]; rfl

theorem orLoad32_local (r am) : Local (orLoad32 r am) := by
  apply Direct.Form.local_of_mem
  intro x m fr g
  have rd := fr.load (a := x.ea am (2+am.tail.length)) (n := 32) g
  refine ⟨g,fun _ => ?_⟩
  simp only [orLoad32,View.ea,View.reg] at rd ⊢
  rw [rd]; rfl

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
