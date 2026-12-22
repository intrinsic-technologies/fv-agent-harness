import Kernel.Proofs.Registers
import Kernel.Proofs.BusMemoryWords
import X86Proofs.Instructions.Rol.Generated.R.Step
import X86Proofs.Instructions.Or.Generated.RR.Step
import X86Proofs.Core.BvKernel.Tactic

namespace Kernel.Proofs.Direct.EgressRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

irq_rule X86Proofs.rol_r16_imm8_step
irq_rule X86Proofs.rol_r16_imm8_rex_step
irq_rule X86Proofs.or_r16_r16_step

set_option maxHeartbeats 1800000

def wordOp (bs : List UInt8) (r : BitVec 5) (bits : Nat)
    (f : View → Runtime.Oracle → BitVec 16 × StatusFlags) : Form where
  bytes := bs
  book := record bs.length (.bits bits) (fun _ => false)
  guard := noGuard
  eval x q :=
    let out := f x q.oracle
    ⟨x.pc + BitVec.ofNat 64 bs.length, x.put r (mergeGPR 16 out.1 (x.reg r)),
      out.2.store x.flags,.none⟩

theorem wordOp_ok {bs : List UInt8} {r : BitVec 5} {bits : Nat}
    {f : View → Runtime.Oracle → BitVec 16 × StatusFlags}
    (step : ∀ [Bindings] (s : BusCpu), IRQ.Armed s → BytesAt s s.RIP bs →
      s.RIP.toNat + bs.length ≤ memoryLimit Uart.Bus →
      X86.Machine.step s = some (.next (afterStep s bs.length fun t =>
        writeOutputs t (.reg r) (f (project t) t.oracle) bits
          (BitVec.add s.RIP (BitVec.ofNat 64 bs.length))))) :
    Verified (wordOp bs r bits f) := by
  intro inst _ _ s h _ hc _
  exact ⟨trivial,_,step s h.armed (encodedAt h hc) hc.low,rfl,
    fixedPart_afterStep_writeOutputs s bs.length r (fun t => f (project t) t.oracle) bits _,
    advancePC h.armed.ready _,rfl,rfl,rfl,.same⟩

def rol16 (m imm : UInt8) : Form :=
  let r := gprNumber 0 0 (modrmRm m)
  let c := shiftCount 16 imm.toBitVec
  wordOp [0x66,0xc1,m,imm] r (rolOracleBits c) fun x q =>
    rolSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit q) c ((x.reg r).setWidth 16)

theorem rol16_ok (m imm : UInt8) (hm : modrmMod m = 3) (hr : modrmReg m = 0) :
    Verified (rol16 m imm) := by
  apply wordOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.rol_r16_imm8_step s h m imm hm hr hc lo

def rol16X (rex m imm : UInt8) : Form :=
  let r := rmReg rex m
  let c := shiftCount 16 imm.toBitVec
  wordOp [0x66,rex,0xc1,m,imm] r (rolOracleBits c) fun x q =>
    rolSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit q) c ((x.reg r).setWidth 16)

theorem rol16X_ok (rex m imm : UInt8) (hx : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hr : modrmReg m = 0) : Verified (rol16X rex m imm) := by
  apply wordOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.rol_r16_imm8_rex_step s h rex m imm hx hm hr hc lo

def or16 (m : UInt8) : Form :=
  let r := gprNumber 0 0 (modrmRm m)
  let src := gprNumber 0 0 (modrmReg m)
  wordOp [0x66,0x09,m] r 1 fun x q =>
    orSpec (oracleBit q) ((x.reg r).setWidth 16) ((x.reg src).setWidth 16)

theorem or16_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (or16 m) := by
  apply wordOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.or_r16_r16_step s h m hm hc lo

theorem low_word (v : BitVec 16) (x : Addr) : (mergeGPR 16 v x).setWidth 16 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change ((X86.Runtime.setSlice x 0 16 v).setWidth 16).getLsbD k = _
  rw [BitVec.getLsbD_setWidth,getLsbD_setSlice _ _ _ _ _ (by omega)]
  simp [hk]

theorem rol_network (m : Ram) (a : Addr) (frame : ByteArray) (off : Nat)
    (low : a.toNat + 2 ≤ 2^30)
    (hi : ramReadByte m a = PacketFilter.byteAt frame off)
    (lo : ramReadByte m (a + 1) = PacketFilter.byteAt frame (off + 1)) :
    (memLoad m a 16).rotateLeft 8 = (PacketFilter.loadBe16 frame off).toBitVec := by
  let b : Uart.Bus := { ram := m, status := 0 }
  have load : memLoad m a 16 = (ramReadU16 m a).toBitVec :=
    (BusMemory.load_ram b a 16 low).symm.trans (BusMemory.load_u16 b a low)
  rw [load,ramReadU16,hi,lo,PacketFilter.loadBe16]
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16,
    UInt16.toBitVec_ofNat]
  bv_kernel

theorem ip2065bb : Site 0x2065bb (rol16 0xc0 8) :=
  ⟨rol16_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2065db : Site 0x2065db (rol16 0xc1 8) :=
  ⟨rol16_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206609 : Site 0x206609 (or16 0xd0) :=
  ⟨or16_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206696 : Site 0x206696 (rol16 0xc3 8) :=
  ⟨rol16_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2066ef : Site 0x2066ef (rol16 0xc3 8) :=
  ⟨rol16_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206705 : Site 0x206705 (rol16 0xc7 8) :=
  ⟨rol16_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206718 : Site 0x206718 (rol16X 0x41 0xc1 8) :=
  ⟨rol16X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206741 : Site 0x206741 (rol16 0xc0 8) :=
  ⟨rol16_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.EgressRun
