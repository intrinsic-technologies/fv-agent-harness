import Kernel.Proofs.PrepCertRegisters
import Kernel.Proofs.StoreSmall

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem ram_write (m : Ram) (a : Addr) {n : Nat} (v : BitVec n) :
    memStore m a v = (Write.store a v).ram m := rfl

namespace Form
open Direct.Form (operandReg extendedReg)

def push (op : UInt8) : Form where
  bytes := [op]
  book := record 1 .push (fun _ => false)
  guard x := Store x.ram (x.sp - 8) 8
  eval x _ := ⟨x.pc+1,x.put 4 (x.sp-8),x.flags,.store (x.sp-8) (x.reg (shortReg op))⟩

theorem push_ok (op : UInt8) (hop : PushOpcode op) : Verified (push op) := by
  intro _ _ _ _ _ s h _ hc g
  have a := h.armed
  have step := IRQ.Library.X86Proofs.push_r64_step s a op hop
    (h.encodedAt hc) (h.low hc) (h.writable g)
  refine ⟨⟨g.2,g.1.2.2.2⟩,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,?_,.memory "store"⟩
  · exact merge64 _ _ _
  · rw [afterStep_push_external,Operand.read_reg64]
    exact ram_write s.external (pushAddr s) ((project s).reg (shortReg op))

def call (disp : BitVec 32) : Form where
  bytes := 0xe8 :: immBytes 32 disp
  book := record 5 .push (fun _ => true)
  guard x := Store x.ram (x.sp - 8) 8 ∧ (x.pc+5+disp.signExtend 64).toNat < 2^30
  eval x _ := ⟨x.pc+5+disp.signExtend 64,x.put 4 (x.sp-8),x.flags,.store (x.sp-8) (x.pc+5)⟩

theorem call_shape (s : X86.State Ram) (next target : Addr) :
    Realizes s (afterStep s 5 fun t => callState (callFrom false t next) next target)
      ⟨target,Vector.set s.GPR (gprIndex 4) (pushAddr s),s.RFLAGS,.store (pushAddr s) next⟩ := by
  refine ⟨rfl,rfl,merge64 s.GPR 4 (pushAddr s),rfl,?_,.memory "store"⟩
  exact Eq.trans (afterStep_call_external s false 5 next target) (ram_write _ _ _)

theorem call_ok (disp : BitVec 32) : Verified (call disp) := by
  intro _ _ _ _ _ s h _ hc g
  have step := IRQ.Library.X86Proofs.call_rel32_step s (h.armed) disp
    (h.encodedAt hc) (h.low hc) (h.bounded g.2) (h.writable g.1)
  exact ⟨⟨g.1.2,g.1.1.2.2.2⟩,_,step,rfl,call_shape s (BitVec.add s.RIP 5#64)
    (BitVec.add (BitVec.add s.RIP 5#64) (disp.signExtend 64))⟩

def pop (op : UInt8) : Form where
  bytes := [op]
  book := record 1 .load (fun _ => false)
  guard x := Read x.ram x.sp 8
  eval x _ := ⟨x.pc+1,Vector.set (x.put 4 (x.sp+8)) (gprIndex (shortReg op)) (memLoad x.ram x.sp 64),
    x.flags,.none⟩

theorem pop_ok (op : UInt8) (hop : PopOpcode op) : Verified (pop op) := by
  intro _ _ _ _ _ s h _ hc g
  have a := h.armed
  have step := IRQ.Library.X86Proofs.pop_r64_step s a op hop
    (h.encodedAt hc) (h.low hc) (h.readable g)
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  let rs := Vector.set s.GPR (gprIndex 4) (mergeGPR 64 (stackPtr s + 8) s.GPR[gprIndex 4])
  change Vector.set rs (gprIndex (shortReg op)) (mergeGPR 64 (memLoad s.external (stackPtr s) 64)
    rs[gprIndex (shortReg op)]) = _
  rw [mergeGPR_64]
  unfold rs
  rw [mergeGPR_64]; rfl

def ret : Form where
  bytes := [0xc3]
  book := record 1 .load (fun _ => true)
  guard x := Read x.ram x.sp 8 ∧ (memLoad x.ram x.sp 64).toNat < 2^30
  eval x _ := ⟨memLoad x.ram x.sp 64,x.put 4 (x.sp+8),x.flags,.none⟩

theorem ret_ok : Verified ret := by
  intro _ _ _ _ _ s h _ hc g
  have rd : stackTop s = memLoad (project s).ram (project s).sp 64 := rfl
  have step := IRQ.Library.X86Proofs.ret_step s (h.armed)
    (h.encodedAt hc) (h.low hc) (h.readable g.1) (h.bounded g.2)
  exact ⟨trivial,_,step,rfl,rfl,rd,merge64 _ _ _,rfl,rfl,.memory "load"⟩

def pushX (rex op : UInt8) : Form where
  bytes := [rex,op]
  book := record 2 .push (fun _ => false)
  guard x := Store x.ram (x.sp - 8) 8
  eval x _ := ⟨x.pc+2,x.put 4 (x.sp-8),x.flags,.store (x.sp-8) (x.reg (extendedReg rex op))⟩

theorem pushX_ok (rex op : UInt8) (hr : RexPrefix rex.toBitVec) (hop : PushOpcode op) :
    Verified (pushX rex op) := by
  intro _ _ _ _ _ s h _ hc g
  have step := IRQ.Library.X86Proofs.push_r64_rex_step s h.armed rex op hr hop
    (h.encodedAt hc) (h.low hc) (h.writable g)
  refine ⟨⟨g.2,g.1.2.2.2⟩,_,step,rfl,rfl,advancePC h.armed.ready _,?_,rfl,?_,.memory "store"⟩
  · exact merge64 _ _ _
  · rw [afterStep_push_external,Operand.read_reg64]
    exact ram_write s.external (pushAddr s) ((project s).reg (extendedReg rex op))

def popX (rex op : UInt8) : Form where
  bytes := [rex,op]
  book := record 2 .load (fun _ => false)
  guard x := Read x.ram x.sp 8
  eval x _ := ⟨x.pc+2,Vector.set (x.put 4 (x.sp+8)) (gprIndex (extendedReg rex op))
    (memLoad x.ram x.sp 64),x.flags,.none⟩

theorem popX_ok (rex op : UInt8) (hr : RexPrefix rex.toBitVec) (hop : PopOpcode op) :
    Verified (popX rex op) := by
  intro _ _ _ _ _ s h _ hc g
  have step := IRQ.Library.X86Proofs.pop_r64_rex_step s h.armed rex op hr hop
    (h.encodedAt hc) (h.low hc) (h.readable g)
  refine ⟨trivial,_,step,rfl,rfl,advancePC h.armed.ready _,?_,rfl,rfl,.memory "load"⟩
  let rs := Vector.set s.GPR (gprIndex 4) (mergeGPR 64 (stackPtr s + 8) s.GPR[gprIndex 4])
  change Vector.set rs (gprIndex (extendedReg rex op)) (mergeGPR 64
    (memLoad s.external (stackPtr s) 64) rs[gprIndex (extendedReg rex op)]) = _
  rw [mergeGPR_64]
  unfold rs
  rw [mergeGPR_64]; rfl

theorem popX_local (rex op) : Local (popX rex op) := by
  apply local_of_mem
  intro x m fr g
  refine ⟨Read.frame g fr,fun _ => ?_⟩
  have rd := Read.load (a := x.sp) (n := 64) g fr
  simp only [popX,View.sp,View.reg] at rd ⊢
  rw [rd]; rfl

def load32 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x8b :: am.modrm r :: am.tail
  book := record (2+am.tail.length) .load (fun _ => false)
  guard x := Read x.ram (x.ea am (2+am.tail.length)) 4
  eval x _ :=
    let k := 2+am.tail.length
    let v := memLoad x.ram (x.ea am k) 32
    ⟨x.pc+BitVec.ofNat 64 k,x.put (gprNumber 0 0 r) (v.setWidth 64),x.flags,.none⟩

theorem load32_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (load32 r am) := by
  intro _ _ _ _ _ s h _ hc g
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Read s.external (am.addrAt s k) 4 := ea.symm ▸
    (show Read s.external ((project s).ea am k) 4 from g)
  have len : (load32 r am).bytes.length = k := by
    simp [load32,k]; omega
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (h.encodedAt hc) (by have low := (h.low hc); rw [len] at low; exact low) (h.readable guard)
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (gprNumber 0 0 r) ((memLoad s.external (am.addrAt s k) 32).setWidth 64) = _
  rw [ea]; rfl

def store32 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x89 :: am.modrm r :: am.tail
  book := record (2+am.tail.length) .store (fun _ => false)
  guard x := Store x.ram (x.ea am (2+am.tail.length)) 4
  eval x _ :=
    let k := 2+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,
      .store (x.ea am k) ((x.reg (gprNumber 0 0 r)).setWidth 32)⟩

theorem store32_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (store32 r am) := by
  intro _ _ _ _ _ s h _ hc g
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Store s.external (am.addrAt s k) 4 := ea.symm ▸
    (show Store s.external ((project s).ea am k) 4 from g)
  have len : (store32 r am).bytes.length = k := by
    simp [store32,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m_r_step s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (h.encodedAt hc) (by have low := (h.low hc); rw [len] at low; exact low) (h.writable guard)
  refine ⟨⟨g.2,g.1.2.2.2⟩,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (ram_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (gprNumber 0 0 r)).setWidth 32)).ram s.external = _
  rw [ea]; rfl

def storeImm (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form where
  bytes := rex :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
  book := record (7+am.tail.length) .store (fun _ => false)
  guard x := Store x.ram (x.ea am (7+am.tail.length)) 8
  eval x _ :=
    let k := 7+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 64)⟩

theorem storeImm_ok (rex : UInt8) (am : AddrMode) (v : BitVec 32)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (storeImm rex am v) := by
  intro _ _ _ _ _ s h _ hc g
  let k := 7+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Store s.external (am.addrAt s k) 8 := ea.symm ▸
    (show Store s.external ((project s).ea am k) 8 from g)
  have len : (storeImm rex am v).bytes.length = k := by
    simp [storeImm,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m64_imm32_step s a rex hr am hv hx hb v
    (h.encodedAt hc) (by have low := (h.low hc); rw [len] at low; exact low) (h.writable guard)
  refine ⟨⟨g.2,g.1.2.2.2⟩,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (ram_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 64)).ram s.external = _
  rw [ea]; rfl

def load64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x8b :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Read x.ram (x.ea am (3+am.tail.length)) 8
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.put (operandReg rex r) (memLoad x.ram a 64),x.flags,.none⟩

theorem load64_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (load64 rex r am) := by
  intro _ _ _ _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Read s.external (am.addrAt s k) 8 := ea.symm ▸
    (show Read s.external ((project s).ea am k) 8 from g)
  have len : (load64 rex r am).bytes.length = k := by
    simp [load64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (h.encodedAt hc) (by have low := (h.low hc); rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  let r' := operandReg rex r
  change Vector.set s.GPR (gprIndex r')
    (mergeGPR 64 (memLoad s.external (am.addrAt s k) 64) s.GPR[gprIndex r']) = _
  rw [ea,mergeGPR_64]; rfl

theorem load64_local (rex r am) : Local (load64 rex r am) := by
  apply local_of_mem
  intro x m h g
  have rd := Read.load (a := x.ea am (3+am.tail.length)) (n := 64) g h
  refine ⟨Read.frame g h,fun _ => ?_⟩
  change Effect.mk _ (x.put (operandReg rex r)
    (memLoad m (x.ea am (3+am.tail.length)) 64)) x.flags .none = _
  rw [rd]; rfl

def store64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x89 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Store x.ram (x.ea am (3+am.tail.length)) 8
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store a (x.reg (operandReg rex r))⟩

theorem store64_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (store64 rex r am) := by
  intro _ _ _ _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Store s.external (am.addrAt s k) 8 := ea.symm ▸
    (show Store s.external ((project s).ea am k) 8 from g)
  have len : (store64 rex r am).bytes.length = k := by
    simp [store64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_m_r_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (h.encodedAt hc) (by have low := (h.low hc); rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
  simp only [sc] at step
  refine ⟨⟨g.2,g.1.2.2.2⟩,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (ram_write _ _ _)
  change (Write.store (am.addrAt s k) ((Operand.reg (operandReg rex r) : Operand 64).read s)).ram
    s.external = _
  rw [ea,Operand.read_reg64]; rfl

theorem store64_local (rex r am) : Local (store64 rex r am) :=
  local_of_mem (fun _ _ fr g => ⟨Store.frame g fr,fun _ => rfl⟩)

def store8X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x88 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Store x.ram (x.ea am (3+am.tail.length)) 1
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store a ((x.reg (operandReg rex r)).setWidth 8)⟩

theorem store8X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (store8X rex r am) := by
  intro _ _ _ _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Store s.external (am.addrAt s k) 1 := ea.symm ▸
    (show Store s.external ((project s).ea am k) 1 from g)
  have len : (store8X rex r am).bytes.length = k := by
    simp [store8X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.X86Proofs.mov_m8_r8_step s a [rex]
    (by simpa using hr.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (by rw [sc]; exact .inl rfl)
    (h.encodedAt hc) (by have low := (h.low hc); rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
  simp only [sc] at step
  refine ⟨⟨g.2,g.1.2.2.2⟩,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (ram_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (operandReg rex r)).setWidth 8)).ram
    s.external = _
  rw [ea]; rfl

theorem store8X_local (rex r am) : Local (store8X rex r am) :=
  local_of_mem (fun _ _ fr g => ⟨Store.frame g fr,fun _ => rfl⟩)

def store8 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x88 :: am.modrm r :: am.tail
  book := record (2+am.tail.length) .store (fun _ => false)
  guard x := Store x.ram (x.ea am (2+am.tail.length)) 1
  eval x _ :=
    let k := 2+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,
      .store (x.ea am k) ((x.reg (gprNumber 0 0 r)).setWidth 8)⟩

theorem store8_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (hs : (gprNumber 0 0 r).toNat < 4) :
    Verified (store8 r am) := by
  intro _ _ _ _ _ s h _ hc g
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Store s.external (am.addrAt s k) 1 := ea.symm ▸
    (show Store s.external ((project s).ea am k) 1 from g)
  have len : (store8 r am).bytes.length = k := by
    simp [store8,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m8_r8_step s a [] (by simp) (by decide)
    rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (.inr hs) (h.encodedAt hc) (by have low := (h.low hc); rw [len] at low; exact low) (h.writable guard)
  refine ⟨⟨g.2,g.1.2.2.2⟩,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (ram_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (gprNumber 0 0 r)).setWidth 8)).ram s.external = _
  rw [ea]; rfl

theorem store8_local (r am) : Local (store8 r am) :=
  local_of_mem (fun _ _ fr g => ⟨Store.frame g fr,fun _ => rfl⟩)

def read8 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x0f :: 0xb6 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Read x.ram (x.ea am (3+am.tail.length)) 1
  eval x _ :=
    let k := 3+am.tail.length
    let v := memLoad x.ram (x.ea am k) 8
    ⟨x.pc+BitVec.ofNat 64 k,x.put (gprNumber 0 0 r) (v.setWidth 64),x.flags,.none⟩

theorem read8_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (read8 r am) := by
  intro _ _ _ _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Read s.external (am.addrAt s k) 1 := ea.symm ▸
    (show Read s.external ((project s).ea am k) 1 from g)
  have len : (read8 r am).bytes.length = k := by
    simp [read8,k]; omega
  have step := IRQ.Library.X86Proofs.movzx_r_m8_step_data s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (h.encodedAt hc) (by have low := (h.low hc); rw [len] at low; exact low) (h.readable guard)
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (gprNumber 0 0 r) ((memLoad s.external (am.addrAt s k) 8).setWidth 64) = _
  rw [ea]; rfl

theorem read8_local (r am) : Local (read8 r am) := by
  apply local_of_mem
  intro x m fr g
  refine ⟨Read.frame g fr,fun sample => ?_⟩
  have rd := Read.load (a := x.ea am (3+am.tail.length)) (n := 8) g fr
  let a := x.ea am (3+am.tail.length)
  rw [show (read8 r am).eval {x with ram := m} sample =
      Effect.mk (x.pc + BitVec.ofNat 64 (3+am.tail.length))
        (x.put (gprNumber 0 0 r) ((memLoad m a 8).setWidth 64)) x.flags .none from rfl]
  unfold a; rw [rd]; rfl

theorem push_local (op) : Local (push op) :=
  local_of_mem (fun _ _ fr g => ⟨Store.frame g fr,fun _ => rfl⟩)

theorem call_local (disp) : Local (call disp) :=
  local_of_mem (op := call disp) (fun _ _ fr g => ⟨⟨Store.frame g.1 fr,g.2⟩,fun _ => rfl⟩)

theorem store32_local (r am) : Local (store32 r am) :=
  local_of_mem (fun _ _ fr g => ⟨Store.frame g fr,fun _ => rfl⟩)

theorem storeImm_local (rex am v) : Local (storeImm rex am v) :=
  local_of_mem (fun _ _ fr g => ⟨Store.frame g fr,fun _ => rfl⟩)

theorem pop_local (op) : Local (pop op) := by
  apply local_of_mem
  intro x m fr g
  refine ⟨Read.frame g fr,fun sample => ?_⟩
  have rd := Read.load (a := x.sp) (n := 64) g fr
  simp only [pop,View.sp,View.reg] at rd ⊢
  rw [rd]; rfl

theorem load32_local (r am) : Local (load32 r am) := by
  apply local_of_mem
  intro x m fr g
  refine ⟨Read.frame g fr,fun sample => ?_⟩
  have rd := Read.load (a := x.ea am (2+am.tail.length)) (n := 32) g fr
  let a := x.ea am (2+am.tail.length)
  rw [show (load32 r am).eval {x with ram := m} sample =
      Effect.mk (x.pc + BitVec.ofNat 64 (2+am.tail.length))
        (x.put (gprNumber 0 0 r) ((memLoad m a 32).setWidth 64)) x.flags .none from rfl]
  unfold a; rw [rd]; rfl

theorem ret_local : Local ret := by
  apply local_of_mem
  intro x m fr g
  have rd := Read.load (a := x.sp) (n := 64) g.1 fr
  refine ⟨⟨Read.frame g.1 fr,?_⟩,fun sample => ?_⟩
  · change (memLoad m x.sp 64).toNat < 2^30
    rw [rd]; exact g.2
  · change Effect.mk (memLoad m x.sp 64) (x.put 4 (x.sp+8)) x.flags .none = _
    rw [rd]; rfl

theorem pushX_local (rex op) : Local (pushX rex op) :=
  local_of_mem (fun _ _ fr g => ⟨Store.frame g fr,fun _ => rfl⟩)

def load32X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x8b :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Read x.ram (x.ea am (3+am.tail.length)) 4
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.put (operandReg rex r) ((memLoad x.ram a 32).setWidth 64),x.flags,.none⟩

theorem load32X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (load32X rex r am) := by
  intro _ _ _ _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Read s.external (am.addrAt s k) 4 := ea.symm ▸
    (show Read s.external ((project s).ea am k) 4 from g)
  have len : (load32X rex r am).bytes.length = k := by
    simp [load32X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (h.encodedAt hc) (by have low := (h.low hc); rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  let r' := operandReg rex r
  change Vector.set s.GPR (gprIndex r')
    (mergeGPR 32 (memLoad s.external (am.addrAt s k) 32) s.GPR[gprIndex r']) = _
  rw [ea]; rfl

theorem load32X_local (rex r am) : Local (load32X rex r am) := by
  apply local_of_mem
  intro x m h g
  have rd := Read.load (a := x.ea am (3+am.tail.length)) (n := 32) g h
  refine ⟨Read.frame g h,fun _ => ?_⟩
  change Effect.mk _ (x.put (operandReg rex r)
    ((memLoad m (x.ea am (3+am.tail.length)) 32).setWidth 64)) x.flags .none = _
  rw [rd]; rfl

def store32X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x89 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Store x.ram (x.ea am (3+am.tail.length)) 4
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store a ((x.reg (operandReg rex r)).setWidth 32)⟩

theorem store32X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (store32X rex r am) := by
  intro _ _ _ _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Store s.external (am.addrAt s k) 4 := ea.symm ▸
    (show Store s.external ((project s).ea am k) 4 from g)
  have len : (store32X rex r am).bytes.length = k := by
    simp [store32X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_m_r_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (h.encodedAt hc) (by have low := (h.low hc); rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
  simp only [sc] at step
  refine ⟨⟨g.2,g.1.2.2.2⟩,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (ram_write _ _ _)
  change (Write.store (am.addrAt s k) ((Operand.reg (operandReg rex r) : Operand 32).read s)).ram
    s.external = _
  rw [ea]; rfl

theorem store32X_local (rex r am) : Local (store32X rex r am) :=
  local_of_mem (fun _ _ fr g => ⟨Store.frame g fr,fun _ => rfl⟩)

def storeImm8 (rex : UInt8) (am : AddrMode) (v : BitVec 8) : Form where
  bytes := rex :: 0xc6 :: am.modrm 0 :: (am.tail ++ immBytes 8 v)
  book := record (4+am.tail.length) .store (fun _ => false)
  guard x := Store x.ram (x.ea am (4+am.tail.length)) 1
  eval x _ :=
    let k := 4+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 8)⟩

def storeImm32 (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form where
  bytes := rex :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
  book := record (7+am.tail.length) .store (fun _ => false)
  guard x := Store x.ram (x.ea am (7+am.tail.length)) 4
  eval x _ :=
    let k := 7+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 32)⟩

end Form

theorem readHeader : Site 0x20a533 (Form.load32X 0x41 1 (.base 15 .none)) :=
  ⟨Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32X_local _ _ _,by decide +kernel,by decide,
    ⟨3,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepCert
