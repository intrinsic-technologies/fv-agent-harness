import Kernel.Proofs.FsSyscallOpenPlanKeep
import Kernel.Proofs.VisitStatPathLocal

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (Scratch)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (BodyKeep CallerPrivate)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {rs : Direct.ProcessRun.Regs} {m n : Ram} {z y u v : View} {p : Fin 16} {i : Nat}
  {d : Fin 32}

def AwayRange (q : Addr) : Prop :=
  q.toNat < 0x211d60 ∨ (0x629440 ≤ q.toNat ∧ q.toNat < 0x1220000) ∨ 0x123ff48 ≤ q.toNat

def AwayKeep (p : Fin 16) (q : Addr) : Prop := Inputs q ∧ AwayRange q ∧ ¬ CallerPrivate p q

theorem awayOfFilter (q : Addr) (hq : Window 0x62a9c0 22 q) : AwayKeep p q := by
  have hp := p.isLt
  unfold Window at hq
  refine ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_,?_⟩
  · unfold AwayRange
    omega
  · unfold CallerPrivate Window
    omega

theorem awayOff {q : Addr} (hk : AwayRange q) {s k : Nat}
    (safe : (0x211d60 ≤ s ∧ s + k ≤ 0x629440) ∨ (0x1220000 ≤ s ∧ s + k ≤ 0x123ff48)) :
    q.toNat + 1 ≤ s ∨ s + k ≤ q.toNat := by
  unfold AwayRange at hk
  omega

theorem awayScratch {q : Addr} (hk : AwayKeep p q) : Inputs q ∧ ¬ Scratch q := by
  refine ⟨hk.1,fun s => ?_⟩
  have b := hk.2.1
  unfold Scratch Window at s
  unfold AwayRange at b
  omega

theorem awayStack {q : Addr} (hk : AwayKeep p q) {s k : Nat} (lo : 0x1220000 ≤ s)
    (hi : s + k ≤ 0x123ff48) : ¬ Window s k q := by
  have b := hk.2.1
  unfold Window
  unfold AwayRange at b
  omega

theorem splitAway (h : AtSplit rs p z y) : Frame (AwayKeep p) z.ram y.ram :=
  (splitStores h).mono fun _ hq => awayStack hq (by decide) (by decide)

theorem madeAway {m' n : Ram} {yc : View} (h : AtSplit rs p z y) (hi : i < 256)
    (low : Frame (fun q : Addr => ¬ Window 0x123fe00 0xe8 q) y.ram m') (cl : OpenCleared m' i yc)
    (names : Frame (Paths.nameOutside i) (openHeadRam yc.ram i) n) (val : BitVec 32) :
    Frame (AwayKeep p) z.ram (memStore n 0x123fee4#64 val) := by
  have bounds := inodeAddr_bounds hi
  refine Frame.afterWrite _ _ _ ((((splitAway h).trans (low.mono ?_)).trans (cl.frame.mono ?_)).trans
    ((openWrites hi names).mono ?_)) (by decide) ?_
  · exact fun _ hq => awayStack hq (by decide) (by decide)
  · intro q hq
    have b := hq.2.1
    unfold AwayRange at b
    unfold openClearOutside
    refine ⟨hq.1,awayStack hq (by decide) (by decide),?_⟩
    unfold Window
    omega
  · intro q hq
    have b := hq.2.1
    unfold AwayRange at b
    unfold Paths.mkdirUntouched
    refine ⟨?_,?_,?_⟩ <;> (unfold Window; omega)
  · intro q hq lo hi'
    simp only [BitVec.reduceToNat] at lo hi'
    exact awayStack hq (s := 0x123fee4) (k := 4) (by decide) (by decide) ⟨by omega,by omega⟩

theorem outcomeAway (hi : i < 256) {words : Nat}
    (out : Open.Mode.Outcome rs u words i p d v) : Frame (AwayKeep p) u.ram v.ram := by
  have bounds := inodeAddr_bounds hi
  have after : ∀ {r : Option Nat} {t : View}, (∀ j, r = some j → j < 128) →
      Open.Mode.After u i r t → Frame (AwayKeep p) u.ram t.ram := by
    intro r t small af
    refine frameOfWrites (af.frame hi) ?_
    intro q hq w hw
    have b := hq.2.1
    simp only [Open.Mode.writes,List.cons_append,List.nil_append,List.mem_cons] at hw
    rcases hw with rfl | rfl | hw
    · exact awayOff b (.inr ⟨by decide,by decide⟩)
    · exact awayOff b (.inr ⟨by decide,by decide⟩)
    cases r with
    | none => simp [Open.Ofile.changes] at hw
    | some j =>
      have hj := small j rfl
      have o := ofileNat hj
      simp only [Open.Ofile.changes,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · exact awayOff b (.inl ⟨by dsimp only; rw [o]; omega,by dsimp only; rw [o]; omega⟩)
      · exact awayOff b (.inl ⟨by dsimp only; omega,by dsimp only; omega⟩)
  match out with
  | .ok _ post =>
    obtain ⟨t,af,hk,t2,rdy,cpl⟩ := post
    have f1 := after (fun j e => by cases e; exact hk) af
    have f2 : Frame (AwayKeep p) t.ram t2.ram := by
      refine frameOfWrites rdy.frame ?_
      intro q hq w hw
      have b := hq.2.1
      simp only [Open.Route.writes,Open.Truncate.changes,List.mem_cons,List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact awayOff b (.inr ⟨by decide,by decide⟩)
      · exact awayOff b (.inr ⟨by decide,by decide⟩)
      · exact awayOff b (.inl ⟨by dsimp only; omega,by dsimp only; omega⟩)
      · exact awayOff b (.inl ⟨by decide,by decide⟩)
      · exact awayOff b (.inl ⟨by dsimp only; omega,by dsimp only; omega⟩)
    have f3 : Frame (AwayKeep p) t2.ram v.ram := by
      rw [cpl.ram]
      refine frameOfWrites (Open.Publish.frame _ _ _ _ _) ?_
      intro q hq w hw
      simp only [Open.Publish.writes,List.mem_cons,List.not_mem_nil,or_false] at hw
      subst hw
      have e := Direct.FsRecovery.descriptor_nat p d
      have hd := d.isLt
      have priv := hq.2.2
      unfold CallerPrivate Window at priv
      dsimp only
      omega
    exact (f1.trans f2).trans f3
  | .full _ _ post =>
    obtain ⟨t,af,ret⟩ := post
    rw [ret.ram]
    exact after (fun _ e => by cases e) af
  | .undo _ _ post =>
    obtain ⟨t,t2,af,rb,ret⟩ := post
    rw [ret.ram]
    refine (after (fun _ e => by cases e) af).trans (frameOfWrites (rb.frame hi) ?_)
    intro q hq w hw
    have b := hq.2.1
    simp only [Open.Rollback.writes,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact awayOff b (.inl ⟨by dsimp only; omega,by dsimp only; omega⟩)
    · exact awayOff b (.inr ⟨by decide,by decide⟩)
    · exact awayOff b (.inr ⟨by decide,by decide⟩)
    · exact awayOff b (.inl ⟨by dsimp only; omega,by dsimp only; omega⟩)
    · exact awayOff b (.inl ⟨by decide,by decide⟩)

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
