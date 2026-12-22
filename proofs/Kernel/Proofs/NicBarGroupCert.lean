import Kernel.Proofs.NicBarGroupOps

namespace Kernel.Proofs.Direct.NicBar.LinkChecks
open X86 X86.Helpers X86.Machine X86Proofs
open EntryRestore.Nic.Link
open LoaderBoundary
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x : View} {start p reject payload other : Addr}

theorem groupGuard (h : Sites p reject payload other) (pc : x.pc = p)
    (group : x.regs[9].toNat < 65536) (idx : x.regs[7].toNat < 16)
    (si : x.regs[6] = 0) (dx : x.regs[2] = 1) :
    Direction.Guard (cost x.regs[9] x.regs[13]) x (Exit reject payload other x) := by
  apply Direction.Checked.NicExec.GuardCert.atPc pc
  unfold cost
  refine rangeGuard h group fun f => ?_
  by_cases above : 4 < x.regs[9].toNat
  · rw [ite_eq_left above,ite_eq_left above]
    exact .done ⟨rfl,KeepsRegs.refl _ _,si,dx,rfl,.inl ⟨rfl,rfl⟩⟩
  rw [ite_eq_right above,ite_eq_right above]
  have small : x.regs[9].toNat < 5 := by omega
  refine maskGuard h small fun k => ?_
  by_cases bit : enabled x.regs[13] x.regs[9] = true
  · rw [ite_eq_left bit,ite_eq_left bit]
    refine oneGuard (r := x.regs) h small fun j => ?_
    by_cases one : x.regs[9] = 1
    · rw [ite_eq_left one,ite_eq_left one]
      exact .done (Exit.rejected dx j)
    rw [ite_eq_right one,ite_eq_right one]
    refine zeroGuard (r := x.regs) h small fun i => ?_
    by_cases zero : x.regs[9] = 0
    · rw [ite_eq_left zero,ite_eq_left zero]
      exact shiftGuard (r := x.regs) h (Exit.link dx idx zero)
    rw [ite_eq_right zero,ite_eq_right zero]
    exact .done (Exit.nonlink dx small one zero i)
  rw [ite_eq_right bit,ite_eq_right bit]
  exact .done (Exit.rejected dx k)

theorem ownerGuard (h : Early start p reject) (ip : x.pc = start) :
    Direction.Guard 4 x (fun y => y.pc = (if bad x.regs then reject else p) ∧
      y.regs = marked x.regs ∧ y.ram = x.ram) := by
  apply Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (Direction.mark _ _ _ (payloadSite h.clear (by decide) (by decide))
      (by intro v _; exact dfBit_store _ v.flags)) rfl trivial (fun _ => .nil) fun q => ?_
  let old := x.regs[6].setWidth 32
  let f := (xorSpec (oracleBit q.oracle) old old).2.store x.flags
  change Direction.Guard 3 ⟨start+2,Vector.set x.regs 6
    ((xorSpec (oracleBit q.oracle) old old).1.setWidth 64),f,x.ram⟩ _
  rw [Form.xor_self]
  refine .issue (Direction.mark _ _ _ (payloadSite h.mark (by decide) (by decide))
      (fun _ _ => rfl)) rfl trivial (fun _ => .nil) fun _ => ?_
  change Direction.Guard 2 ⟨start+2+5,marked x.regs,f,x.ram⟩ _
  refine .issue (Direction.mark _ _ _ (payloadSite h.check (by decide) (by decide))
      (by intro v _; exact dfBit_store _ v.flags)) rfl trivial (fun _ => .nil) fun _ => ?_
  change Direction.Guard 1 ⟨start+2+5+4,marked x.regs,
    (cmpSpec ((marked x.regs)[8].setWidth 8) 1).store f,x.ram⟩ _
  refine Direction.Checked.NicExec.GuardCert.jcc
    (Direction.mark _ _ _ (payloadSite h.above (by decide) (by decide)) (fun _ _ => rfl))
    reject p h.taken h.fall h.low rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_ja,decide_eq_true_eq,
    show (marked x.regs)[8] = x.regs[8] by simp [marked]]
  rfl

theorem validate (h : Early start p reject) (s : Sites p reject payload other)
    (ip : x.pc = start) (group : x.regs[9].toNat < 65536) (idx : x.regs[7].toNat < 16) :
    Direction.Guard (checkedCost x.regs) x (fun y =>
      Exit reject payload other {x with regs := marked x.regs} y ∧
      (bad x.regs → y.pc = reject)) := by
  unfold checkedCost
  apply (ownerGuard h ip).bind
  rintro ⟨pc,r,f,m⟩ ⟨hp,hr,hm⟩
  change pc = _ at hp
  change r = _ at hr
  change m = _ at hm
  subst pc r m
  by_cases rejectNow : bad x.regs
  · rw [ite_eq_left rejectNow,ite_eq_left rejectNow]
    exact .done ⟨⟨rfl,KeepsRegs.refl _ _,by simp [marked],by simp [marked],
      rfl,.inl ⟨rfl,rfl⟩⟩,fun _ => rfl⟩
  rw [ite_eq_right rejectNow,ite_eq_right rejectNow]
  have g : (marked x.regs)[9].toNat < 65536 := by simpa [marked] using group
  have i : (marked x.regs)[7].toNat < 16 := by simpa [marked] using idx
  have checked := groupGuard (x := ⟨p,marked x.regs,f,x.ram⟩) s rfl g i
    (by simp [marked]) (by simp [marked])
  simp only [show (marked x.regs)[9] = x.regs[9] by simp [marked],
    show (marked x.regs)[13] = x.regs[13] by simp [marked]] at checked
  exact checked.weaken fun _ z =>
    ⟨⟨z.ram,z.keep,z.si,z.dx,z.group,z.route⟩,fun badByte => (rejectNow badByte).elim⟩

end Kernel.Proofs.Direct.NicBar.LinkChecks
