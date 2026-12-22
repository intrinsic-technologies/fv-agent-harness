import Kernel.Proofs.PrepPciEnable
import Kernel.Proofs.PrepMapLift

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x y : View} {g : Setup} {a : UInt32} {i : Nat} {pc loopPC donePC : Addr}
variable {before after bars : List UInt32} {I : Nat → View → Prop}

structure Wrote (donePC : Addr) (I : Nat → View → Prop) (m : Ram)
    (bars : List UInt32) (x : View) (p : Pci) : Prop where
  ip : x.pc = donePC
  sp : x.sp = 0x123fec0
  final : I 6 x
  kept : Kept 0x123fec0 m x.ram
  pci : p = barState 5 bars

def WritesBar (g : Setup) (loopPC donePC : Addr) (I : Nat → View → Prop)
    (before after : List UInt32) : Prop :=
  ∀ ⦃i : Nat⦄ ⦃x : View⦄ ⦃a : UInt32⦄, i < 6 → x.pc = loopPC → x.sp = 0x123fec0 →
    Low x.ram → I i x → Block g x {latch := a, bars := updating before after i}
      (fun y p => (y.pc = if i+1 < 6 then loopPC else donePC) ∧ y.sp = 0x123fec0 ∧
        I (i+1) y ∧ Kept 0x123fec0 x.ram y.ram ∧ p = barState i (updating before after (i+1)))

theorem WritesBar.rest (step : WritesBar g loopPC donePC I before after)
    (n : Nat) (count : i+n = 5)
    (ip : x.pc = loopPC) (sp : x.sp = 0x123fec0) (back : Low x.ram) (inv : I i x) :
    Block g x {latch := a,bars := updating before after i}
      (Wrote donePC I x.ram (updating before after 6)) := by
  induction n generalizing x a i with
  | zero =>
    have last : i = 5 := by omega
    subst i
    refine Block.weaken (step (by decide) ip sp back inv) ?_
    rintro z p ⟨atEnd,stack,out,k,eq⟩
    exact ⟨by simpa using atEnd,stack,out,k,eq⟩
  | succ n ih =>
    refine Block.bind (step (by omega) ip sp back inv) ?_
    rintro z p ⟨atNext,stack,next,k,rfl⟩
    rw [ite_eq_left (by omega)] at atNext
    refine Block.weaken (ih (a := barAddr i) (i := i+1) (by omega) atNext stack k.back next) ?_
    intro t r res
    exact ⟨res.ip,res.sp,res.final,k.trans res.kept,res.pci⟩

theorem WritesBar.all (step : WritesBar g loopPC donePC I before after)
    (lb : before.length = 6) (la : after.length = 6)
    (ip : x.pc = loopPC) (sp : x.sp = 0x123fec0) (back : Low x.ram) (inv : I 0 x) :
    Block g x {latch := a,bars := before} (Wrote donePC I x.ram after) := by
  have done : updating before after 6 = after := by
    rw [updating,← la,List.take_length,la,← lb,List.drop_length,List.append_nil]
  have ready : updating before after 0 = before := by simp [updating]
  have run := step.rest (a := a) 5 rfl ip sp back inv
  rw [done,ready] at run
  exact run

structure SelectBX (pc : Addr) : Prop where
  di : Immediate pc 0xbf 0xcf8
  si : PrepCert.Site (pc+5) (Form.move32 0xde)
  call : CallCode (pc+7) 0x2074d5

def bxArgs (x : View) (pc : Addr) : View :=
  ⟨pc+7,(Vector.set x.regs 7 0xcf8).set 6 ((x.regs[3].setWidth 32).setWidth 64),x.flags,x.ram⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem SelectBX.cert {w : InitialWorld} {l : Loader} (code : SelectBX pc) (ip : x.pc = pc) :
    PrepCert.Cert w l 2 x (fun y => y = bxArgs x pc) := by
  refine code.di.cert (by decide) ip ?_
  refine PrepCert.Cert.issue code.si rfl trivial fun _ => ⟨?_,trivial,.done ?_⟩
  · change inText (pc+5+2)
    rw [BitVec.add_assoc]
    exact code.call.1.1
  · let r := Vector.set x.regs 7 (0xcf8#64)
    change (⟨pc+5+2,r.set 6 ((r[3].setWidth 32).setWidth 64),x.flags,x.ram⟩ : View) = _
    rw [BitVec.add_assoc]
    simp [r,bxArgs]

theorem SelectBX.run (code : SelectBX pc) (ip : x.pc = pc) (sp : x.sp = 0x123fec0)
    (back : Low x.ram) (bx : x.regs[3] = (barAddr i).toBitVec.setWidth 64) (hi : i < 6) :
    Block g x {latch := a,bars} (fun y p => IOResult x (pc+12) (barAddr i) y ∧ p = barState i bars) := by
  refine Block.exactView (code.cert ip) ?_
  have keep : KeepsRegs [0,2,6,7] x.regs (bxArgs x pc).regs := by
    intro j hj hj'
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj'
    simp (disch := omega) only [bxArgs,Vector.getElem_set_ne]
  have st : (bxArgs x pc).sp = 0x123fec0 := (keep 4 (by decide) (by decide)).trans sp
  refine Block.weaken (code.call.output (g := g) (port := 0xcf8) (v := barAddr i) rfl st back ?_ ?_
    (select {latch := a,bars} (barAddr i) (bar_selected hi bars))) ?_
  · simp [bxArgs]
  · simp [bxArgs,bx]
  · rintro y q ⟨out,eq⟩
    exact ⟨out.prepend keep (.refl _ back) (BitVec.add_assoc _ _ _),eq⟩

end Kernel.Proofs.Direct.PrepPci
