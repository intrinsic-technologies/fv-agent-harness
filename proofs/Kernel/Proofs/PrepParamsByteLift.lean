import Kernel.Proofs.PrepParamsByteRegs
import Kernel.Proofs.PrepParamsLoads
import Kernel.Proofs.PrepParamsTags
import Kernel.Proofs.PrepCertRegisters

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem RegStep.prep {op : Form} (h : RegStep op) : PrepCert.Verified op := by
  intro _ _ _ _ tick s hs _ code _
  obtain ⟨nw,t,step,book,fixed,pc,regs,flags,mem,trace⟩ :=
    h s s.external tick hs.armed (hs.encodedAt code) (hs.low code)
  refine ⟨?_,t,step,book,fixed,pc,regs,flags,?_,?_⟩
  · change PrepCert.Allowed (op.eval (regView s s.external) ⟨_,tick⟩).write
    rw [nw]; trivial
  · change t.external = (op.eval (regView s s.external) ⟨_,tick⟩).write.ram s.external
    rw [nw]; exact mem
  · rw [trace]; exact .same

theorem Bytes.read {m : Ram} {a : Addr} {xs : List UInt8} (h : Bytes m a xs)
    {i : Nat} (hi : i < xs.length) : PrepCert.Read m (a + BitVec.ofNat 64 i) 1 := by
  obtain ⟨lo,up,gap,sep,byte⟩ := h
  have eq := addr_sum a i (by omega)
  refine ⟨by omega,⟨by omega,by omega⟩,?_,by omega,?_⟩
  · intro j hj
    obtain rfl : j = 0 := by omega
    rw [show a + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 i from BitVec.add_zero _,
      byte _ hi,List.getElem?_eq_getElem hi]
    rfl
  · intro p hp
    unfold PrepCert.Scratch at hp
    omega

def loadForm (bs : List UInt8) (k : Nat) (am : AddrMode) (act : ReadAction) : Form where
  bytes := bs
  book := record k .load (fun _ => false)
  guard x := PrepCert.Read x.ram (x.ea am k) 1
  eval x _ := act.eval x k (memLoad x.ram (x.ea am k) 8)

theorem ReadAction.none (act : ReadAction) (x : View) (k : Nat) (b : BitVec 8) :
    (act.eval x k b).write = .none := by cases act <;> rfl

theorem ReadStep.prep {bs : List UInt8} {k : Nat} {am : AddrMode} {act : ReadAction}
    (h : ReadStep bs k am act) : PrepCert.Verified (loadForm bs k am act) := by
  intro _ _ _ _ _ s hs _ code g
  have ea := PrepCert.effective s am k
  have safe : DataReadable s (am.addrAt s k) 1 := by
    rw [ea]
    exact hs.readable g
  have raw := h s hs.armed (hs.encodedAt code) (hs.low code) safe
  rw [ea] at raw
  obtain ⟨t,step,book,fixed,pc,regs,flags,mem,port⟩ := raw
  refine ⟨?_,t,step,book,fixed,pc,regs,flags,?_,port⟩
  · simp only [loadForm,ReadAction.none]
    trivial
  · simp only [loadForm,ReadAction.none,Write.ram]
    exact mem

theorem loadForm_local (bs : List UInt8) (k : Nat) (am : AddrMode) (act : ReadAction) :
    PrepCert.Local (loadForm bs k am act) := by
  apply PrepCert.Form.local_of_mem
  intro x m keep g
  let a := x.ea am k
  change PrepCert.Read x.ram a 1 at g
  have saved := PrepCert.Read.load (a := a) (n := 8) g keep
  refine ⟨g.frame keep,?_⟩
  intro sample
  change act.eval {x with ram := m} k (memLoad m a 8) = act.eval x k (memLoad x.ram a 8)
  rw [saved]
  cases act <;> rfl

end Kernel.Proofs.Direct.PrepParams

namespace Kernel.Proofs.Direct.PrepCert.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Proofs.Direct.PrepParams
set_option autoImplicit false
set_option maxRecDepth 8192

def read8X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  loadForm (rex :: 0x0f :: 0xb6 :: am.modrm r :: am.tail)
    (4 + am.tail.length) am (.extend (Direct.Form.operandReg rex r))

theorem read8X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (read8X rex r am) :=
  ReadStep.prep (read8X_step rex r am hr hv hx hb)

theorem read8X_local (rex r am) : Local (read8X rex r am) := loadForm_local _ _ _ _

def cmpMemImm8 (am : AddrMode) (v : UInt8) : Form :=
  loadForm (0x80 :: am.modrm 7 :: (am.tail ++ [v])) (3 + am.tail.length) am (.cmp v)

theorem cmpMemImm8_ok (am : AddrMode) (v : UInt8)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Verified (cmpMemImm8 am v) :=
  ReadStep.prep (cmpMemImm8_step am v hv hx hb)

theorem cmpMemImm8_local (am v) : Local (cmpMemImm8 am v) := loadForm_local _ _ _ _

def cmpMemImm8X (rex : UInt8) (am : AddrMode) (v : UInt8) : Form :=
  loadForm (rex :: 0x80 :: am.modrm 7 :: (am.tail ++ [v])) (4 + am.tail.length) am (.cmp v)

theorem cmpMemImm8X_ok (rex : UInt8) (am : AddrMode) (v : UInt8)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (cmpMemImm8X rex am v) :=
  ReadStep.prep (cmpMemImm8X_step rex am v hr hv hx hb)

theorem cmpMemImm8X_local (rex am v) : Local (cmpMemImm8X rex am v) := loadForm_local _ _ _ _

end Kernel.Proofs.Direct.PrepCert.Form
