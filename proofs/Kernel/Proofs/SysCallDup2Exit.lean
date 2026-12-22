import Kernel.Proofs.SysCallDup2ReplacementRuntime
import Kernel.Proofs.SysCallDup2Channels
import Kernel.Proofs.SysCallDup2UsedPipes
import Kernel.Proofs.ColdGuardSlotFcntlAlias

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.FsRun (RuntimeTables Balanced poolWords)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll ReleaseP Room putMemory PutEffect
  PutFixed UsedAt UsedBytes Retains Survivors)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted file flags Stack Caller refAddr ref_nat
  slot_nat lookupResult status)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
local notation "lm" => KernelLinkMap.pinned

variable {w : Kernel.Spec.World.InitialWorld} {x y z : View} {p : Fin 16} {ret : Addr} {words : Nat}

def UseSet (x : View) (p : Fin 16) (tables : FdTables x.ram) (q : Fin 4) : Prop :=
  ¬ Early x p → ∀ (occ : file x.ram p x.regs[2] ≠ 0) (small : x.regs[2].toNat < 32),
    UsedAt (putMemory (callRam x x p) ((x.regs[4]-40)-8) ((x.regs[4]-40)+32)
      ((file x.ram p x.regs[6]).setWidth 64) (targetIndex x p occ (file_bound tables p small))) q

theorem sys_dup2V (pc : x.pc = 0x202df0) (c : Caller x p ret) (deep : 0x1220060 ≤ x.regs[4].toNat)
    (tables : FdTables x.ram) (bal : Balanced x.ram) (inv : RamfsInv words x.ram)
    (hw : words ≤ 0x40000) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP (UseSet x p tables))
      (prologueCost x p + tailCost x p tables) x (Dup2Post x p ret words tables) := by
  have pro := (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Dup2.prologue pc c).mono
    (T := ReleaseP (UseSet x p tables)) fun _ hp => FsRecovery.Close.ReleaseP.kept hp
  refine AvoidCert.bind pro ?_
  intro y hy
  unfold tailCost
  by_cases e : Early x p
  · rw [dite_eq_left e]
    rw [ite_eq_left e] at hy
    exact .done (.inl ⟨e,hy⟩)
  rw [dite_eq_right e]
  rw [ite_eq_right e] at hy
  obtain ⟨small6,small2,ok⟩ := notEarly e
  by_cases h : file x.ram p x.regs[2] = 0
  · rw [dite_eq_left h]
    exact ((emptyPath hy c small6 small2 ok h).mono fun _ hp => ReleaseAll.of hp).weaken
      fun z hz => .inr (.inl ⟨y,hy,e,h,hz⟩)
  · rw [dite_eq_right h,← releaseCost_body hy]
    have k : ∀ q, UseSet x p tables q → UsedAt (putMemory (callRam x y p) ((x.regs[4]-40)-8)
        ((x.regs[4]-40)+32) ((file y.ram p y.regs[6]).setWidth 64)
        (targetIndex x p h (file_bound tables p small2))) q := by
      have e1 : callRam x y p = callRam x x p := by unfold callRam; rw [frame_body hy,file_body hy]
      rw [e1,file_body hy]
      exact fun q hq => hq e h small2
    exact (releasePathU (words := words) hy c deep small6 small2 ok h tables bal inv hw k).weaken
      fun z hz => .inr (.inr ⟨y,h,small2,hy,e,hz⟩)

theorem width16 (n : BitVec 16) : (n.setWidth 64).setWidth 16 = n := by
  first
    | rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
    | (apply BitVec.eq_of_toNat_eq; simp)

theorem width8 (n : BitVec 8) : (n.setWidth 64).setWidth 8 = n := by
  first
    | rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
    | (apply BitVec.eq_of_toNat_eq; simp)

theorem early_value (x : View) (p : Fin 16) : earlyResult x p ≠ KernelObjects.Dispatch.kBlock := by
  intro eq
  unfold earlyResult at eq
  split at eq
  · unfold lookupResult status at eq
    split at eq
    · exact absurd eq (by decide)
    · split at eq
      · exact absurd eq (by decide)
      · exact absurd eq (by decide)
  · split at eq
    · exact absurd eq (by decide)
    · rename_i big
      have le : x.regs[2].toNat ≤ 31 := by omega
      rw [eq] at le
      exact absurd le (by decide)

theorem small_value {a : Addr} (small : a.toNat < 32) : a ≠ KernelObjects.Dispatch.kBlock := by
  intro eq
  rw [eq] at small
  exact absurd small (by decide)

theorem put_alias (M : Ram) (b : Body x y) (small6 : x.regs[6].toNat < 32)
    (small2 : x.regs[2].toNat < 32) :
    Fcntl.Alias x.ram (Fcntl.put M p x.regs[2] (((file y.ram p y.regs[6]).setWidth 64).setWidth 16)
      (((flags y.ram p y.regs[6]).setWidth 64).setWidth 8 &&& 2)) p
      (Fcntl.index x.regs[2] small2) (Fcntl.index x.regs[6] small6) := by
  have wr := Fcntl.put_written M p small2 (((file y.ram p y.regs[6]).setWidth 64).setWidth 16)
    (((flags y.ram p y.regs[6]).setWidth 64).setWidth 8 &&& 2)
  constructor
  · rw [Fcntl.number_at _ p small2,Fcntl.number_at _ p small6,wr.number,width16,file_body b]
  · rw [Fcntl.mark_at _ p small6,Fcntl.mark_at _ p small2,wr.flag,width8,flags_body b,
      BitVec.and_assoc,BitVec.and_self]
    exact id

section frames
variable {i : Fin 16}

theorem fixed_stack (sp : x.regs[4] = 0x123ff18) (c : Caller x p ret) (y : View) :
    Frame (FsRecovery.Close.Fixed i 0x123ff18 96) y.ram (frame (x.regs[4]-40) y) := by
  obtain ⟨area,_⟩ := stackArea c.stack
  have s40 : (x.regs[4]-40).toNat = 0x123fef0 := by rw [sp]; rfl
  refine (frame_frame area y).mono fun a ha win => ?_
  have h := ha.1
  unfold Window at win
  rw [s40] at win
  change a.toNat + 96 < 0x123ff18 ∨ 0x123ff18 ≤ a.toNat at h
  omega

theorem fixed_counted (m : Ram) {n : BitVec 16} (ok : Valid n) :
    Frame (FsRecovery.Close.Fixed i 0x123ff18 96) m (counted m n) := by
  have rn := ref_nat ok
  have hn := ok.2
  unfold counted
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro a ha lo hi
  have h := ha.2.2.1 ⟨n.toNat-1,by omega⟩
  dsimp only at h
  omega

theorem fixed_put (m : Ram) {d : Addr} (small : d.toNat < 32) (a : BitVec 16) (b : BitVec 8) :
    Frame (FsRecovery.Close.Fixed i 0x123ff18 96) m (Fcntl.put m i d a b) := by
  have addr := slot_nat i small
  have hi := i.isLt
  refine (put_outside small m a b).mono fun q hq win => ?_
  have h := hq.2.1
  unfold FsRecovery.Close.OutsideTable at h
  unfold Window at win
  omega

theorem fixed_push (sp : x.regs[4] = 0x123ff18) (m : Ram) (v : Addr) :
    Frame (FsRecovery.Close.Fixed i 0x123ff18 96) m (memStore m ((x.regs[4]-40)-8) v) := by
  have s48 : ((x.regs[4]-40)-8).toNat = 0x123fee8 := by rw [sp]; rfl
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro a ha lo hi
  have h := ha.1
  change a.toNat + 96 < 0x123ff18 ∨ 0x123ff18 ≤ a.toNat at h
  rw [s48] at lo hi
  omega

theorem fixed_release (sp : x.regs[4] = 0x123ff18) {m n : Ram} {bp bx : Addr} {j : Fin 128}
    (put : PutEffect m ((x.regs[4]-40)-8) bp bx j words n) :
    Frame (FsRecovery.Close.Fixed i 0x123ff18 96) m n := by
  have s48 : ((x.regs[4]-40)-8).toNat = 0x123fee8 := by rw [sp]; rfl
  have st : Room ((x.regs[4]-40)-8) 40 := by unfold Room; rw [s48]; decide
  refine (put.frame st).mono fun a ha => ?_
  obtain ⟨stk,_,files,inode,pipes⟩ := ha
  show PutFixed _ _ a
  unfold PutFixed
  change a.toNat + 96 < 0x123ff18 ∨ 0x123ff18 ≤ a.toNat at stk
  refine ⟨?_,files j,inode,pipes⟩
  rw [s48]
  omega

end frames

structure Dup2Exit (w : Kernel.Spec.World.InitialWorld) (i : Fin 16) (x : View) (tables : FdTables x.ram)
    (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = x.regs[4]+8
  bx : z.regs[3] = x.regs[3]
  r15 : z.regs[15] = x.regs[15]
  value : z.regs[0] ≠ KernelObjects.Dispatch.kBlock
  frame : Frame (FsRecovery.Close.Fixed i 0x123ff18 96) x.ram z.ram
  runtime : RuntimeTables w z.ram
  chan : Retains x.ram z.ram ∨
    ∃ d old : Fin 32, RetainsExcept i d x.ram z.ram ∧ Fcntl.Alias x.ram z.ram i d old
  used : ∀ q, UsedAt z.ram q → UseSet x i tables q
  raw : Caller x i 0x200cae ∧ 0x1220060 ≤ x.regs[4].toNat ∧ Balanced x.ram ∧
    Dup2Post x i 0x200cae poolWords tables z

theorem dup2Exit {i : Fin 16} (c : Caller x i 0x200cae) (sp : x.regs[4] = 0x123ff18)
    (rt : RuntimeTables w x.ram) (tables : FdTables x.ram)
    (post : Dup2Post x i 0x200cae poolWords tables z) : Dup2Exit w i x tables z := by
  have deep : 0x1220060 ≤ x.regs[4].toNat := by rw [sp]; decide
  have raw := And.intro c (And.intro deep (And.intro rt.balanced post))
  rcases post with ⟨e,back⟩ | ⟨y,b,e,h,pc,zsp,ax,keep,ram⟩ |
    ⟨y,occ,small2,b,e,pc,zsp,ax,keep,mid,put,ram⟩
  · refine ⟨back.pc,back.sp,back.regs 3 (by decide) (by decide),back.regs 15 (by decide) (by decide),
      by rw [back.result]; exact early_value x i,by rw [back.ram]; exact .refl _,
      by rw [back.ram]; exact rt,
      .inl ⟨fun _ _ _ => by rw [back.ram]; exact ⟨rfl,rfl⟩,by rw [back.ram]; exact Survivors.refl _⟩,
      (fun _ _ ne => absurd e ne),raw⟩
  · obtain ⟨small6,small2,ok⟩ := notEarly e
    have okn : Valid (file y.ram i y.regs[6]) := by rw [file_body b]; exact ok
    refine ⟨pc,zsp,keep 3 (by decide) (by decide),keep 15 (by decide) (by decide),
      by rw [ax]; exact small_value small2,?_,by rw [ram]; exact empty_runtime b c rt small6 small2 ok h,
      .inr ⟨Fcntl.index x.regs[2] small2,Fcntl.index x.regs[6] small6,
        by rw [ram]; exact empty_retains b c rt.balanced small6 small2 ok,
        by rw [ram]; exact put_alias _ b small6 small2⟩,
      (fun _ _ _ occ => absurd h occ),raw⟩
    rw [ram,← b.ram]
    unfold emptyRam
    exact (fixed_stack sp c y).trans ((fixed_counted _ okn).trans (fixed_put _ small2 _ _))
  · obtain ⟨small6,_,ok⟩ := notEarly e
    have okn : Valid (file y.ram i y.regs[6]) := by rw [file_body b]; exact ok
    refine ⟨pc,zsp,keep 3 (by decide) (by decide),keep 15 (by decide) (by decide),
      by rw [ax]; exact small_value small2,?_,?_,
      .inr ⟨Fcntl.index x.regs[2] small2,Fcntl.index x.regs[6] small6,
        by rw [ram]; exact release_retains b c rt.balanced deep small6 small2 ok put _ _,
        by rw [ram]; exact put_alias _ b small6 small2⟩,?_,raw⟩
    · have f4 : Frame (FsRecovery.Close.Fixed i 0x123ff18 96)
          (counted (frame (x.regs[4]-40) y) (file y.ram i y.regs[6])) (callRam x y i) := by
        unfold callRam
        exact (fixed_put _ small2 _ _).trans (fixed_push sp _ _)
      rw [ram,← b.ram]
      exact (fixed_stack sp c y).trans ((fixed_counted _ okn).trans
        (f4.trans ((fixed_release sp put).trans (fixed_put _ small2 _ _))))
    · rw [ram]
      exact release_runtime b c rt deep small6 small2 ok occ put _ _
        (by rw [width16,file_body b])
    · intro q used _ occ' small'
      have fr : Frame (UsedBytes (fun _ => True)) mid z.ram := by
        rw [ram]
        have addr := slot_nat i small2
        have hi := i.isLt
        refine (put_outside small2 mid _ _).mono fun a ha win => ?_
        obtain ⟨u,_,uw⟩ := ha
        have := u.isLt
        unfold BootRow Window at uw win
        omega
      have back := FsRecovery.Close.NoAllocationOn.ofFrame fr q trivial used
      rw [put.ram] at back
      have e1 : callRam x y i = callRam x x i := by unfold callRam; rw [frame_body b,file_body b]
      rw [e1,file_body b] at back
      exact back

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
