import Kernel.Proofs.HighCertPublic
import Kernel.Proofs.HighCopySlot

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {p a : Addr} {n : Nat}

def OffKey (w : InitialWorld) (p : Addr) (n : Nat) :=
  ∀ i, i < n → ¬ w.inPayload 3 (p + bump i)

theorem OffKey.sub (h : OffKey w p n) (i k : Nat) (fit : i+k ≤ n) :
    OffKey w (p + bump i) k := by
  intro j hj
  rw [BitVec.add_assoc,bump_add]
  exact h _ (by omega)

theorem OffKey.low (hw : valid w) (bound : p.toNat + n ≤ 2^32) : OffKey w p n := by
  intro i hi
  rw [payload_iff hw]
  unfold bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem Region.offKey {P : Addr → Prop} {m m' : Ram}
    (h : Region P m a p n) (off : OffKey w p n)
    (fr : Frame (fun q => ¬ w.inPayload 3 q) m m') : Region P m' a p n := by
  refine ⟨h.mapping,fun i hi => ?_⟩
  rw [fr _ (off i hi)]
  exact h.present i hi

theorem OffKey.load {m m' : Ram} (off : OffKey w p (n/8))
    (fr : Frame (fun q => ¬ w.inPayload 3 q) m m') : memLoad m' p n = memLoad m p n :=
  memLoad_congr fun i hi => congrArg (fun b : Option UInt8 => b.getD 0) (fr _ (off i hi))

namespace Form

theorem read8_public (r am) (off : OffKey w p 1) : Public w (read8 p r am) := by
  intro _ x m fr g
  change Read x.ram (x.ea am (3+am.tail.length)) p 1 at g
  refine ⟨g.offKey off fr,fun _ => ?_⟩
  change Effect.mk _ (x.put (gprNumber 0 0 r) ((memLoad m p 8).setWidth 64)) x.flags .none = _
  rw [OffKey.load (n := 8) off fr]
  rfl

theorem load64_public (rex r am) (off : OffKey w p 8) : Public w (load64 p rex r am) := by
  intro _ x m fr g
  change Read x.ram (x.ea am (3+am.tail.length)) p 8 at g
  refine ⟨g.offKey off fr,fun _ => ?_⟩
  change Effect.mk _ (x.put (Direct.Form.operandReg rex r) (memLoad m p 64)) x.flags .none = _
  rw [OffKey.load (n := 64) off fr]
  rfl

theorem store8X_public (rex r am) (off : OffKey w p 1) : Public w (store8X p rex r am) := by
  intro _ x m fr g
  change Store x.ram (x.ea am (3+am.tail.length)) p 1 at g
  exact ⟨g.offKey off fr,fun _ => rfl⟩

theorem store64_public (rex r am) (off : OffKey w p 8) : Public w (store64 p rex r am) := by
  intro _ x m fr g
  change Store x.ram (x.ea am (3+am.tail.length)) p 8 at g
  exact ⟨g.offKey off fr,fun _ => rfl⟩

theorem storeImm_public (rex am v) (off : OffKey w p 8) : Public w (storeImm p rex am v) := by
  intro _ x m fr g
  change Store x.ram (x.ea am (7+am.tail.length)) p 8 at g
  exact ⟨g.offKey off fr,fun _ => rfl⟩

end Form

namespace PublicTrack
open Kernel.Proofs.Direct.HighCopy
variable {s ret dst d src : Addr} {x y : View} {i : Nat}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem zero_cycle_high (h : ZeroCaller s ret dst d x) (dest : OffKey w d 4096)
    (log : ∀ k, k < 4096 → J (d + bump k) 0)
    (hi : i < 512) (loop : ZeroLoop x s dst d i y) :
    PublicTrack w D J 4 y (ZeroLoop x s dst d (i+1)) := by
  have pc : y.pc = 0x206f70 := loop.pc.trans (by simp [ZeroPage.next,Nat.ne_of_lt hi])
  have area : HighCert.Store x.ram dst d 4096 := ⟨.inl h.high,h.present⟩
  have stable : Stable D (ZeroPage.offset d i) 8 :=
    high_stable (h.high.sub (8*i) 8 (by omega))
  apply PublicTrack.atPc pc
  refine PublicTrack.memory (HighCert.ip206f70 (ZeroPage.offset d i) stable)
    (Form.storeImm_public _ _ _ (dest.sub (8*i) 8 (by omega))) rfl ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.storeImm,loop.ptr,loop.index,scaled]
    exact (area.keep loop.keep).sub (8*i) 8 (by omega)
  · intro _ p v mem _
    obtain ⟨k,hk,rfl,rfl⟩ := zero_log (d := d) hi mem
    exact log k hk
  · exact PublicTrack.ofDirect (zero_tail h hi loop)

theorem kzero_page (h : ZeroCaller s ret dst d x) (dest : OffKey w d 4096)
    (log : ∀ k, k < 4096 → J (d + bump k) 0) :
    PublicTrack w D J 2060 x (ZeroPost s ret dst d x) :=
  (PublicTrack.ofDirect (zero_start h)).bind (k := 2050) fun _ start =>
    (PublicTrack.iterate (ZeroLoop x s dst d) (fun hi => zero_cycle_high h dest log hi)
      512 rfl start).bind (k := 2) fun _ done => PublicTrack.ofDirect (zero_restore h done)

theorem fill_cycle_high (h : FillCaller s ret dst d n x) (dest : OffKey w d n)
    (log : ∀ k, k < n → J (d + bump k) (Fill.value x))
    (hi : i < n) (loop : FillLoop x s dst d n i y) :
    PublicTrack w D J 4 y (FillLoop x s dst d n (i+1)) := by
  have pc : y.pc = 0x206f00 := loop.pc.trans (by simp [Fill.next,Nat.ne_of_lt hi])
  have high := h.high (by omega)
  have area : HighCert.Store x.ram dst d n := ⟨.inl high,h.present⟩
  have index : y.regs[1] = bump i := loop.index.trans (ite_eq_right (by omega))
  have srcReg := loop.regs 6 (by decide) (by decide)
  apply PublicTrack.atPc pc
  refine PublicTrack.memory (HighCert.ip206f00 (d+bump i) (high_stable high i hi))
    (Form.store8X_public _ _ _ (dest.sub i 1 hi)) rfl ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.store8X,loop.ptr,index]
    exact (area.keep loop.keep).sub i 1 hi
  · intro _ p v mem _
    change (p,v) ∈ (Write.store (d+bump i) (y.regs[6].setWidth 8)).journal at mem
    rw [srcReg] at mem
    obtain ⟨rfl,rfl⟩ := fill_log (x := x) (d := d) (i := i) mem
    exact log i hi
  · direct_regs [HighCert.Form.store8X,srcReg]
    exact PublicTrack.ofDirect (fill_tail h hi loop)

theorem memset (h : FillCaller s ret dst d n x) (dest : OffKey w d n)
    (log : ∀ k, k < n → J (d + bump k) (Fill.value x)) :
    PublicTrack w D J (Fill.cost n) x (FillPost s ret dst d n x) :=
  (PublicTrack.ofDirect (fill_start_high h)).bind fun _ start =>
    (PublicTrack.iterate (FillLoop x s dst d n) (fun hi => fill_cycle_high h dest log hi)
      n (Nat.zero_add n) start).bind fun _ done => PublicTrack.ofDirect (fill_restore h done)

theorem copy_cycle (h : Caller s ret dst d src a n x)
    (source : OffKey w a n) (dest : OffKey w d n)
    (rd : Stable D a n) (wr : Stable D d n) (log : Log J x.ram d a n)
    (hi : i < n) (loop : Loop x s dst d a n i y) :
    PublicTrack w D J 5 y (Loop x s dst d a n (i+1)) := by
  have pc : y.pc = 0x206e70 := loop.pc.trans (by simp [PrepCopy.next,Nat.ne_of_lt hi])
  have idx : y.regs[1] = bump i := loop.idx.trans (ite_eq_right (by omega))
  have srcReg := (loop.regs 6 (by decide) (by decide)).trans h.srcReg
  have inp := h.input (by omega)
  have out := h.area (by omega)
  apply PublicTrack.atPc pc
  refine PublicTrack.memory (HighCert.ip206e70 (a+bump i) (rd i hi))
    (Form.read8_public _ _ (source.sub i 1 hi)) rfl ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.read8,srcReg,idx]
    exact (inp.keep loop.mem.present).sub i 1 hi
  · intro _ _ _ mem
    cases mem
  direct_regs [HighCert.Form.read8]
  refine PublicTrack.memory (HighCert.ip206e74 (d+bump i) (wr i hi))
    (Form.store8X_public _ _ _ (dest.sub i 1 hi)) rfl ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.store8X,loop.ptr,idx]
    exact (out.keep loop.mem.present).sub i 1 hi
  · intro _ p v mem _
    simp [HighCert.Form.store8X,View.reg,Direct.Form.operandReg,gprNumber,rexR] at mem
    obtain ⟨rfl,get⟩ := copy_log loop hi (inp.present i hi) mem
    exact log i hi v get
  · direct_regs [HighCert.Form.store8X]
    exact PublicTrack.ofDirect (copy_tail (h.buffers (by omega)) h.bound hi loop)

theorem memcpy (h : Caller s ret dst d src a n x)
    (source : OffKey w a n) (dest : OffKey w d n)
    (rd : Stable D a n) (wr : Stable D d n) (log : Log J x.ram d a n) :
    PublicTrack w D J (cost n) x (Post s ret dst d a n x) :=
  (PublicTrack.ofDirect (copy_start_high h)).bind fun _ start =>
    (PublicTrack.iterate (Loop x s dst d a n) (fun hi => copy_cycle h source dest rd wr log hi)
      n (Nat.zero_add n) start).bind fun _ done =>
        PublicTrack.ofDirect (copy_restore h.stack h.target h.disjoint h.fetch h.len done)

end PublicTrack
end Kernel.Proofs.Direct.HighCert

namespace Kernel.Proofs.Direct.SlotModel.HighCert
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
export Kernel.Proofs.Direct.HighCert (OffKey)
namespace Form
export Kernel.Proofs.Direct.HighCert.Form (read8_public load64_public)
end Form

slot_rule HighCert.Form.store8X_public
slot_rule HighCert.Form.store64_public
slot_rule HighCert.Form.storeImm_public
slot_rule HighCert.PublicTrack.zero_cycle_high
slot_rule HighCert.PublicTrack.kzero_page
slot_rule HighCert.PublicTrack.fill_cycle_high
slot_rule HighCert.PublicTrack.memset
slot_rule HighCert.PublicTrack.copy_cycle
slot_rule HighCert.PublicTrack.memcpy
end Kernel.Proofs.Direct.SlotModel.HighCert
