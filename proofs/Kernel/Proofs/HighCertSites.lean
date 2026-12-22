import Kernel.Proofs.HighCertSteps

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace Form

variable {D : Addr → Prop}

theorem local_of_mem {op : Form}
    (h : ∀ (x : View) (m : Ram), Frame (Support D) x.ram m → op.guard x →
      op.guard {x with ram := m} ∧ ∀ sample, op.eval {x with ram := m} sample = op.eval x sample) :
    Local D op := by
  intro x y eq g
  have ey : y = {x with ram := y.ram} := by
    cases x; cases y
    obtain ⟨rfl,rfl,rfl,_⟩ := eq
    rfl
  rw [ey]
  exact h x _ eq.mem g

def read8 (p : Addr) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x0f :: 0xb6 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Read x.ram (x.ea am (3+am.tail.length)) p 1
  eval x _ :=
    let k := 3+am.tail.length
    let v := memLoad x.ram p 8
    ⟨x.pc+BitVec.ofNat 64 k,x.put (gprNumber 0 0 r) (v.setWidth 64),x.flags,.none⟩

theorem read8_ok (p : Addr) (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (read8 p r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Read s.external.ram (am.addrAt s k) p 1 := ea.symm ▸
    (show Read s.external.ram ((project s).ea am k) p 1 from g)
  have rd := Region.busLoad (s := s) (n := 8) guard
  have len : (read8 p r am).bytes.length = k := by
    simp [read8,k]; omega
  have step := IRQ.Library.Kernel.Proofs.Direct.HighCert.movzx_r_m8_step_data s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low) p h.mapped guard
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (gprNumber 0 0 r) ((memLoad s.external p 8).setWidth 64) = _
  rw [rd]; rfl

theorem read8_local (p : Addr) (r am)
    (stable : ∀ i, i < 1 → Dma (p + bump i) → D (p + bump i)) :
    Local D (read8 p r am) := by
  apply local_of_mem
  intro x m fr g
  change Read x.ram (x.ea am (3+am.tail.length)) p 1 at g
  have rd := Region.load (n := 8) g stable fr
  refine ⟨g.transfer (fun _ => id) stable fr,fun _ => ?_⟩
  change Effect.mk _ (x.put (gprNumber 0 0 r) ((memLoad m p 8).setWidth 64)) x.flags .none = _
  rw [rd]; rfl

def store8X (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x88 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Store x.ram (x.ea am (3+am.tail.length)) p 1
  eval x _ :=
    let k := 3+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store p ((x.reg (Direct.Form.operandReg rex r)).setWidth 8)⟩

theorem store8X_ok (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (store8X p rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Store s.external.ram (am.addrAt s k) p 1 := ea.symm ▸
    (show Store s.external.ram ((project s).ea am k) p 1 from g)
  have len : (store8X p rex r am).bytes.length = k := by
    simp [store8X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.Kernel.Proofs.Direct.HighCert.mov_m8_r8_step s a [rex]
    (by simpa using hr.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (by rw [sc]; exact .inl rfl)
    (encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low) p h.mapped
    (by rw [sc]; exact guard)
  simp only [sc] at step
  refine ⟨⟨_,guard⟩,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store p (((project s).reg (Direct.Form.operandReg rex r)).setWidth 8)).bus
    s.external = _
  rfl

theorem store8X_local (p : Addr) (rex r am)
    (stable : ∀ i, i < 1 → Dma (p + bump i) → D (p + bump i)) :
    Local D (store8X p rex r am) := by
  apply local_of_mem
  intro x m fr g
  change Store x.ram (x.ea am (3+am.tail.length)) p 1 at g
  exact ⟨g.transfer (fun _ => Writable.readable) stable fr,fun _ => rfl⟩

def storeImm (p : Addr) (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form where
  bytes := rex :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
  book := record (7+am.tail.length) .store (fun _ => false)
  guard x := Store x.ram (x.ea am (7+am.tail.length)) p 8
  eval x _ :=
    let k := 7+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store p (v.signExtend 64)⟩

theorem storeImm_ok (p : Addr) (rex : UInt8) (am : AddrMode) (v : BitVec 32)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (storeImm p rex am v) := by
  intro inst _ _ s h _ hc g
  let k := 7+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Store s.external.ram (am.addrAt s k) p 8 := ea.symm ▸
    (show Store s.external.ram ((project s).ea am k) p 8 from g)
  have len : (storeImm p rex am v).bytes.length = k := by
    simp [storeImm,k]; omega
  have step := IRQ.Library.Kernel.Proofs.Direct.HighCert.mov_m64_imm32_step s a rex hr am hv hx hb v
    (encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low) p h.mapped guard
  refine ⟨⟨_,guard⟩,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store p (v.signExtend 64)).bus s.external = _
  rfl

theorem storeImm_local (p : Addr) (rex am v)
    (stable : ∀ i, i < 8 → Dma (p + bump i) → D (p + bump i)) :
    Local D (storeImm p rex am v) := by
  apply local_of_mem
  intro x m fr g
  change Store x.ram (x.ea am (7+am.tail.length)) p 8 at g
  exact ⟨g.transfer (fun _ => Writable.readable) stable fr,fun _ => rfl⟩

def load64 (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x8b :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Read x.ram (x.ea am (3+am.tail.length)) p 8
  eval x _ :=
    let k := 3+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.put (Direct.Form.operandReg rex r) (memLoad x.ram p 64),x.flags,.none⟩

theorem load64_ok (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (load64 p rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Read s.external.ram (am.addrAt s k) p 8 := ea.symm ▸
    (show Read s.external.ram ((project s).ea am k) p 8 from g)
  have len : (load64 p rex r am).bytes.length = k := by
    simp [load64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.Kernel.Proofs.Direct.HighCert.mov_r_m_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low) p h.mapped
    (by rw [sc]; exact guard)
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  have rd := Region.busLoad (s := s) (n := 64) guard
  let r' := Direct.Form.operandReg rex r
  change Vector.set s.GPR (gprIndex r')
    (mergeGPR 64 (memLoad s.external p 64) s.GPR[gprIndex r']) = _
  rw [rd,mergeGPR_64]; rfl

theorem load64_local (p : Addr) (rex r am)
    (stable : ∀ i, i < 8 → Dma (p + bump i) → D (p + bump i)) :
    Local D (load64 p rex r am) := by
  apply local_of_mem
  intro x m fr g
  change Read x.ram (x.ea am (3+am.tail.length)) p 8 at g
  have rd := Region.load (n := 64) g stable fr
  refine ⟨g.transfer (fun _ => id) stable fr,fun _ => ?_⟩
  change Effect.mk _ (x.put (Direct.Form.operandReg rex r) (memLoad m p 64)) x.flags .none = _
  rw [rd]; rfl

def store64 (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x89 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Store x.ram (x.ea am (3+am.tail.length)) p 8
  eval x _ :=
    let k := 3+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store p (x.reg (Direct.Form.operandReg rex r))⟩

theorem store64_ok (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (store64 p rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Store s.external.ram (am.addrAt s k) p 8 := ea.symm ▸
    (show Store s.external.ram ((project s).ea am k) p 8 from g)
  have len : (store64 p rex r am).bytes.length = k := by
    simp [store64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.Kernel.Proofs.Direct.HighCert.mov_m_r_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low) p h.mapped
    (by rw [sc]; exact guard)
  simp only [sc] at step
  refine ⟨⟨_,guard⟩,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store p ((Operand.reg (Direct.Form.operandReg rex r) : Operand 64).read s)).bus
    s.external = _
  rw [Operand.read_reg64]; rfl

theorem store64_local (p : Addr) (rex r am)
    (stable : ∀ i, i < 8 → Dma (p + bump i) → D (p + bump i)) :
    Local D (store64 p rex r am) := by
  apply local_of_mem
  intro x m fr g
  change Store x.ram (x.ea am (3+am.tail.length)) p 8 at g
  exact ⟨g.transfer (fun _ => Writable.readable) stable fr,fun _ => rfl⟩

end Form

section Present
variable {P : Addr → Prop} {a p : Addr} {m m' : Ram} {n : Nat}

theorem Region.available (h : Region P m a p n) (sub : ∀ q, P q → Readable q)
    (i : Nat) (hi : i < n) : Available m (p + bump i) :=
  ⟨h.support sub (fun _ _ _ => trivial) i hi,h.present i hi⟩

theorem Region.replay (h : Region P m a p n) (sub : ∀ q, P q → Readable q)
    (hf : Frame (Available m) m m') : Region P m' a p n := by
  refine ⟨h.mapping,fun i hi => ?_⟩
  rw [hf _ (h.available sub i hi)]
  exact h.present i hi

theorem Region.value (h : Read m a p (n/8))
    (hf : Frame (Available m) m m') : memLoad m' p n = memLoad m p n :=
  memLoad_congr fun i hi => congrArg (fun b : Option UInt8 => b.getD 0)
    (hf _ (h.available (fun _ => id) i hi))

namespace Form

theorem read8_present (p : Addr) (r am) : LocalPresent (read8 p r am) := by
  intro x m fr g
  change Read x.ram (x.ea am (3+am.tail.length)) p 1 at g
  have rd := Region.value (n := 8) g fr
  refine ⟨g.replay (fun _ => id) fr,fun _ => ?_⟩
  change Effect.mk _ (x.put (gprNumber 0 0 r) ((memLoad m p 8).setWidth 64)) x.flags .none = _
  rw [rd]; rfl

theorem load64_present (p : Addr) (rex r am) : LocalPresent (load64 p rex r am) := by
  intro x m fr g
  change Read x.ram (x.ea am (3+am.tail.length)) p 8 at g
  have rd := Region.value (n := 64) g fr
  refine ⟨g.replay (fun _ => id) fr,fun _ => ?_⟩
  change Effect.mk _ (x.put (Direct.Form.operandReg rex r) (memLoad m p 64)) x.flags .none = _
  rw [rd]; rfl

theorem store8X_present (p : Addr) (rex r am) : LocalPresent (store8X p rex r am) := by
  intro x m fr g
  change Store x.ram (x.ea am (3+am.tail.length)) p 1 at g
  exact ⟨g.replay (fun _ => Writable.readable) fr,fun _ => rfl⟩

theorem store64_present (p : Addr) (rex r am) : LocalPresent (store64 p rex r am) := by
  intro x m fr g
  change Store x.ram (x.ea am (3+am.tail.length)) p 8 at g
  exact ⟨g.replay (fun _ => Writable.readable) fr,fun _ => rfl⟩

theorem storeImm_present (p : Addr) (rex am v) : LocalPresent (storeImm p rex am v) := by
  intro x m fr g
  change Store x.ram (x.ea am (7+am.tail.length)) p 8 at g
  exact ⟨g.replay (fun _ => Writable.readable) fr,fun _ => rfl⟩

end Form

end Present

theorem stableByte {D : Addr → Prop} {p : Addr} (h : Dma p → D p) :
    ∀ i, i < 1 → Dma (p + bump i) → D (p + bump i) := by
  intro i hi
  have eq : i = 0 := by omega
  rw [eq,show p + bump 0 = p from BitVec.add_zero p]
  exact h

theorem ip206e70 (p : Addr) {D : Addr → Prop} (stable : Dma p → D p) :
    Site D 0x206e70 (Form.read8 p 7 (.sib 6 (some 1) 0 .none)) :=
  ⟨Form.read8_ok _ _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.read8_local _ _ _ (stableByte stable),by dsimp only [Form.read8]; decide +kernel,
    by intro s t; rfl,Form.read8_present _ _ _⟩

theorem ip205e1c (p : Addr) {D : Addr → Prop} (stable : Dma p → D p) :
    Site D 0x205e1c (Form.read8 p 1 (.base 2 .none)) :=
  ⟨Form.read8_ok _ _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.read8_local _ _ _ (stableByte stable),by dsimp only [Form.read8]; decide +kernel,
    by intro s t; rfl,Form.read8_present _ _ _⟩

theorem ip206e74 (p : Addr) {D : Addr → Prop} (stable : Dma p → D p) :
    Site D 0x206e74 (Form.store8X p 0x40 7 (.sib 0 (some 1) 0 .none)) :=
  ⟨Form.store8X_ok _ _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store8X_local _ _ _ _ (stableByte stable),by dsimp only [Form.store8X]; decide +kernel,
    by intro s t; rfl,Form.store8X_present _ _ _ _⟩

theorem ip206f00 (p : Addr) {D : Addr → Prop} (stable : Dma p → D p) :
    Site D 0x206f00 (Form.store8X p 0x40 6 (.sib 0 (some 1) 0 .none)) :=
  ⟨Form.store8X_ok _ _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store8X_local _ _ _ _ (stableByte stable),by dsimp only [Form.store8X]; decide +kernel,
    by intro s t; rfl,Form.store8X_present _ _ _ _⟩

theorem ip206f70 (p : Addr) {D : Addr → Prop}
    (stable : ∀ i, i < 8 → Dma (p + bump i) → D (p + bump i)) :
    Site D 0x206f70 (Form.storeImm p 0x48 (.sib 0 (some 1) 3 .none) 0) :=
  ⟨Form.storeImm_ok _ _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.storeImm_local _ _ _ _ stable,by dsimp only [Form.storeImm]; decide +kernel,
    by intro s t; rfl,Form.storeImm_present _ _ _ _⟩

theorem ip206fd0 (p : Addr) {D : Addr → Prop}
    (stable : ∀ i, i < 8 → Dma (p + bump i) → D (p + bump i)) :
    Site D 0x206fd0 (Form.load64 p 0x48 6 (.sib 0 (some 2) 3 .none)) :=
  ⟨Form.load64_ok _ _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load64_local _ _ _ _ stable,by dsimp only [Form.load64]; decide +kernel,
    by intro s t; rfl,Form.load64_present _ _ _ _⟩

theorem ip206fd4 (p : Addr) {D : Addr → Prop}
    (stable : ∀ i, i < 8 → Dma (p + bump i) → D (p + bump i)) :
    Site D 0x206fd4 (Form.store64 p 0x48 6 (.sib 1 (some 2) 3 .none)) :=
  ⟨Form.store64_ok _ _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store64_local _ _ _ _ stable,by dsimp only [Form.store64]; decide +kernel,
    by intro s t; rfl,Form.store64_present _ _ _ _⟩

end Kernel.Proofs.Direct.HighCert
