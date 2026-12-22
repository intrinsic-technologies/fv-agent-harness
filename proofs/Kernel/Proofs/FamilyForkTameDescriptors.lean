import Kernel.Proofs.FamilyForkTameChild

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev ChildCert (c : Fin 16) :=
  AvoidCert (PSet c) Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped

theorem narrow (c : Fin 16) {n : Nat} {x : View} {Q : View → Prop} (h : TCert n x Q) :
    ChildCert c n x Q :=
  AvoidCert.mono h fun _ k => k.1

set_option Elab.async false
fork_tame SlotModel.FsRecovery.Fork.select
fork_tame SlotModel.FsRecovery.Fork.lookup
fork_tame SlotModel.FsRecovery.Fork.address
fork_tame SlotModel.FsRecovery.Fork.advance
fork_tame SlotModel.FsRecovery.Fork.leave
end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Fork
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
open Kernel.Proofs.Direct.FsRecovery Kernel.Proofs.Direct.FsRecovery.Fork
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.ForkTame (ChildCert narrow TCert)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.SlotModel.ForkTame (mark)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
local notation "lm" => KernelLinkMap.pinned
variable {x y : View} {p c : Fin 16} {d : Fin 32}

theorem enterTame (pc : x.pc = 0x208620) (sp : x.regs[4] = 0x123fee8) :
    TCert 3 x (Entered x) := by
  apply AvoidCert.atPc pc
  tame_step ip208620 with [sp]
  · slot_guard [sp]
  tame_step ip208621 with [sp]
  tame_step ip208624 with [sp]
  apply AvoidCert.done
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c⟩ := free
    simp [Ne.symm a, Ne.symm b, Ne.symm c]
  · rfl

theorem addRefP (c : Fin 16) {n : Nat} (bound : n ≤ 128)
    (pc : x.pc = if n = 0 then 0x20863b else 0x208669)
    (rcx : x.regs[1] = BitVec.ofNat 64 n) :
    ChildCert c (if n = 0 then 0 else 4) x (Updated x (Direct.FsRecovery.bump x.ram n)) := by
  cases n with
  | zero => exact .done ⟨pc,.refl _ _,rfl⟩
  | succ j =>
    have hj : j < 128 := bound
    refine (narrow c (ForkTame.Checked.SlotModel.FsRecovery.Fork.address hj pc rcx)).bind (k := 2) ?_
    rintro y ⟨ip,offset,keep,ram⟩
    apply (incrementP c hj ip offset).weaken
    rintro z ⟨out,regs,write⟩
    exact ⟨out,regs.symm ▸ keep,write.trans (congrArg (fun m => Direct.FsRecovery.bump m (j+1)) ram)⟩

theorem unmarkedP (diff : p ≠ c) (bound : number (Direct.FsRecovery.entry x.ram p d) ≤ 128)
    (pc : x.pc = 0x20864e) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c) :
    ChildCert c (copyCost (Direct.FsRecovery.entry x.ram p d)) x
      (Updated x (Direct.FsRecovery.bump (memStore x.ram (fdAddr lm c d) (Direct.FsRecovery.entry x.ram p d))
        (number (Direct.FsRecovery.entry x.ram p d)))) := by
  refine (copyP pc index src dst).bind (k := 3 + if number (Direct.FsRecovery.entry x.ram p d) = 0 then 0 else 4) ?_
  intro y hy
  have src' := (hy.regs 6 (by decide) (by decide)).trans src
  have index' := (hy.regs 0 (by decide) (by decide)).trans index
  have eq : Direct.FsRecovery.entry y.ram p d = Direct.FsRecovery.entry x.ram p d := by
    rw [hy.ram, store_entry, ite_eq_right (fun h => diff h.1)]
  have looked := narrow c (ForkTame.Checked.SlotModel.FsRecovery.Fork.lookup hy.pc index' src')
  rw [eq] at looked
  refine looked.bind (k := if number (Direct.FsRecovery.entry x.ram p d) = 0 then 0 else 4) ?_
  intro z hz
  apply (addRefP c bound hz.pc hz.rcx).weaken
  intro t ht
  refine ⟨ht.pc,hy.regs.trans (hz.regs.trans ht.regs),?_⟩
  rw [ht.ram,hz.ram,hy.ram]

theorem bodyP (diff : p ≠ c) (bound : number (Direct.FsRecovery.entry x.ram p d) ≤ 128)
    (pc : x.pc = 0x208644) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c) :
    ChildCert c (bodyCost (Direct.FsRecovery.entry x.ram p d)) x (Updated x (forkStep x.ram p c d)) := by
  unfold bodyCost
  apply (narrow c (ForkTame.Checked.SlotModel.FsRecovery.Fork.select pc index src)).bind
  rintro y ⟨ip,regs,ram⟩
  have index' : y.regs[0] = BitVec.ofNat 64 d.val := by rw [regs,index]
  have dst' : y.regs[7] = proc lm c := by rw [regs,dst]
  by_cases h : (Direct.FsRecovery.entry x.ram p d).extractLsb' 16 8 &&& 2 = 0
  · rw [ite_eq_left h] at ip ⊢
    have src' : y.regs[6] = proc lm p := by rw [regs,src]
    have b : number (Direct.FsRecovery.entry y.ram p d) ≤ 128 := by rw [ram]; exact bound
    have u := unmarkedP diff b ip index' src' dst'
    rw [ram] at u
    apply u.weaken
    intro z hz
    refine ⟨hz.pc,?_,?_⟩
    · rw [← regs]
      exact hz.regs
    · rw [hz.ram,forkStep,inherited,ite_eq_left h]
  · rw [ite_eq_right h] at ip ⊢
    apply (clearP ip index' dst').weaken
    rintro z ⟨out,keep,write⟩
    refine ⟨out,?_,?_⟩
    · rw [keep,regs]
      exact .refl _ _
    · rw [write,ram,forkStep,inherited,ite_eq_right h]
      rfl

theorem nextP (diff : p ≠ c) (bound : Bounded x.ram p)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c)
    (iter : Iteration x p c d.val y) :
    ChildCert c (bodyCost (Direct.FsRecovery.entry x.ram p d) + 3) y (Iteration x p c (d.val+1)) := by
  have pc : y.pc = 0x208644 := iter.pc.trans (ite_eq_right (Nat.ne_of_lt d.isLt))
  have src' := (iter.regs 6 (by decide) (by decide)).trans src
  have dst' := (iter.regs 7 (by decide) (by decide)).trans dst
  have eq : Direct.FsRecovery.entry y.ram p d = Direct.FsRecovery.entry x.ram p d := by
    rw [iter.ram,(fork_prefix diff bound d.val (by omega)).2,ite_eq_right (fun h => diff h.1)]
  have b : number (Direct.FsRecovery.entry y.ram p d) ≤ 128 := by rw [eq]; exact bound d
  have update := bodyP diff b pc iter.index src' dst'
  rw [eq] at update
  apply update.bind
  intro z hz
  have index := (hz.regs 0 (by decide) (by decide)).trans iter.index
  apply (narrow c (ForkTame.Checked.SlotModel.FsRecovery.Fork.advance (d := d) hz.pc index)).weaken
  intro t ht
  refine ⟨ht.pc,ht.index,iter.regs.trans ?_,?_⟩
  · exact (hz.regs.mono (d := [0,1]) (by simp)).trans (ht.regs.mono (by simp))
  · rw [ht.ram,hz.ram,iter.ram,forkPrefix,dite_eq_left d.isLt]

theorem loopP (diff : p ≠ c) (bound : Bounded x.ram p)
    (pc : x.pc = 0x208644) (index : x.regs[0] = 0)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c)
    (n : Nat) (hn : n ≤ 32) :
    ChildCert c (loopCost x.ram p n) x (Iteration x p c n) := by
  induction n with
  | zero => exact .done ⟨pc,index,.refl _ _,rfl⟩
  | succ n ih =>
    have lt : n < 32 := by omega
    rw [loopCost,dite_eq_left lt]
    exact (ih (by omega)).bind fun _ prev => nextP (d := ⟨n,lt⟩) diff bound src dst prev

theorem fd_fork_copyP (diff : p ≠ c) (bound : Bounded x.ram p)
    (pc : x.pc = 0x208620) (sp : x.regs[4] = 0x123fee8)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c)
    (ret : memLoad x.ram 0x123fee8 64 = 0x2015b7) :
    ChildCert c (cost x.ram x.regs[5] p) x (Exit x p c) := by
  unfold cost
  apply (narrow c (enterTame pc sp)).bind
  intro y hy
  rw [Nat.add_comm 1]
  refine AvoidCert.jump (mark _ _ ip208626 rfl unchanged) 0x208644 (by decide +kernel) (by decide) hy.pc ?_
  have b : Bounded y.ram p := by rw [hy.ram]; exact stack_bound bound _
  have s := (hy.regs 6 (by decide) (by decide)).trans src
  have t := (hy.regs 7 (by decide) (by decide)).trans dst
  have walk := loopP (x := {y with pc := 0x208644}) diff b rfl hy.index s t 32 (by decide)
  have mem : y.ram = stack x.ram x.regs[5] := hy.ram
  rw [← mem]
  apply walk.bind
  intro z hz
  have stack' := (hz.regs 4 (by decide) (by decide)).trans hy.stack
  have effect : z.ram = output x.ram x.regs[5] p c := by
    exact hz.ram.trans (congrArg (fun m => forkPrefix m p c 32) mem)
  obtain ⟨old,back⟩ := saved_words diff bound ret
  rw [← effect] at old back
  apply (narrow c (ForkTame.Checked.SlotModel.FsRecovery.Fork.leave hz.pc stack' old back)).weaken
  intro u hu
  refine ⟨hu.pc,hu.sp,?_,hu.ram.trans effect⟩
  intro j hj free
  by_cases eq : j = 5
  · subst j
    exact hu.saved
  · simp at free
    exact (hu.regs j hj (by simp; omega)).trans
      ((hz.regs j hj (by simp; omega)).trans (hy.regs j hj (by simp; omega)))

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Fork
