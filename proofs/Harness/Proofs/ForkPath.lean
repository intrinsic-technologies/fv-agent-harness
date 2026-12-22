import Harness.Proofs.ForkReturn

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

theorem stackExpand (le : a.toNat ≤ sp.toNat) (hx : StackPart a x) : StackPart sp x :=
  ⟨hx.1,Nat.lt_of_lt_of_le hx.2 le⟩

theorem copyExpand (le : a.toNat ≤ sp.toNat) (hx : CopyWrites a dst x) : CopyWrites sp dst x :=
  hx.imp_left fun h => h.imp_left (stackExpand le)

theorem newExpand (le : a.toNat ≤ sp.toNat) (hx : NewMask a dst b x) : NewMask sp dst b x :=
  hx.imp (fun h => h.imp_left (stackExpand le)) (fun h => h.imp_left (stackExpand le))

theorem FirstFree.unique (h : FirstFree m dst) (h' : FirstFree m src) : dst = src := by
  apply Fin.ext
  have a : ¬dst.val < src.val := fun lt => h'.2.1 dst h.1 lt h.2.2
  have b : ¬src.val < dst.val := fun lt => h.2.1 src h'.1 lt h'.2.2
  omega

theorem forkFind (o : Ordinary r) (h : Reached r k root 0x2013f0)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret)
    (space : Space (M r k) sp 25) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr src) (live : LiveTables (M r k)) :
    (∃ l v, SyscallResult r k l root ret sp v (ForkWrites (M r k) sp src) ∧
      ForkOutcome (M r k) (M r l) src v) ∨
    (∃ (l : Nat) (dst : Fin 16), Reached r l root 0x201455 ∧ ForkStack r k l sp ret ∧
      Flow r k l (StackPart sp) ∧ reg (stage r l) 4 = forkSP sp ∧
      reg (stage r l) 13 = reg (stage r k) 13 ∧ reg (stage r l) 3 = Roles.procAddr src ∧
      reg (stage r l) 14 = num dst.val ∧ Space (M r l) (forkSP sp) 20 ∧
      canFork (M r k) src ≠ 0 ∧ (nextPid (M r k)).toNat ≤ 0x7ffffffe ∧ FirstFree (M r k) dst) := by
  by_cases deny : canFork (M r k) src = 0
  · have res := sys_fork_eperm o h ptr top low di live deny
    exact .inl ⟨_,_,stackFailed res (.inl ⟨deny,rfl⟩)⟩
  by_cases full : 0x7ffffffe < (nextPid (M r k)).toNat
  · have res := sys_fork_pid_eagain o h ptr top low di live deny full
    exact .inl ⟨_,_,stackFailed res (.inr ⟨deny,.inl ⟨full,rfl⟩⟩)⟩
  obtain ⟨d,ax,g,fl⟩ := sys_fork_pid_check (sp := sp) o h di live deny
  rw [ite_eq_right full] at d
  obtain ⟨d1,fl1,ptr1,_,g1,le,room,words⟩ := forkEnter (depth := 20) o d
    ((g 4 (by decide)).trans ptr) (stackTop fl top) (flowSpace fl space)
  have pre := fl.trans fl1
  have eq : forkWords r (k+5) ret = forkWords r k ret := by
    unfold forkWords; rw [g 3 (by decide),g 12 (by decide),g 14 (by decide),g 15 (by decide),g 5 (by decide)]
  rw [eq] at words
  have stack : ForkStack r k (k+11) sp ret := ⟨words,le,by have := top.hi; omega,low⟩
  obtain ⟨l,fl2,p,r13,bx,result⟩ := chooseSlot o d1
    ((g1 7 (by decide) (by decide)).trans ((g 7 (by decide)).trans di))
    ptr1 (live.flow pre)
  have saved := stack.move fl2 (fun _ hz _ _ => hz.2)
  have start := pre.trans (fl2.allow fun _ => stackExpand (stackSmall stack))
  have keep := r13.trans ((g1 13 (by decide) (by decide)).trans (g 13 (by decide)))
  have busy (n) (hb : BusyUntil (M r (k+11)) n) : BusyUntil (M r k) n := by
    intro s lo hi; exact fun e => hb s lo hi ((stateStack pre s).trans e)
  rcases result with ⟨none,pc,v⟩|⟨dst,first,pc,sel⟩
  · exact .inl ⟨_,_,forkEmpty o pc saved p keep (v.trans ((g1 0 (by decide) (by decide)).trans ax))
      start deny (by omega) (busy 16 none)⟩
  exact .inr ⟨l,dst,pc,saved,start,p,keep,bx,sel,flowSpace fl2 room,deny,by omega,
    first.1,busy _ first.2.1,(stateStack pre dst).symm.trans first.2.2⟩

theorem forkPublish {s t : Nat} (o : Ordinary r) (pc : Reached r t root 0x2014a0)
    (gt : ForkRegs r t (forkSP sp) (childOffset dst) (reg (stage r k) 13) dst src)
    (stack : ForkStack r k s sp ret) (saved : Flow r k s (SaveMask sp src))
    (fits : ¬ImageTooLarge (M r s) dst src) (image : Flow r s t (CopyWrites (forkSP sp) dst))
    (copied : CopiedImage (M r s) (M r t) dst src) (space : Space (M r t) (forkSP sp) 2)
    (facts : ForkFacts r k root src) (first : FirstFree (M r k) dst) :
    ∃ l, SyscallResult r k l root ret sp ((nextPid (M r k)).setWidth 64) (ForkWrites (M r k) sp src) ∧
      ForkChild (M r k) (M r l) dst src := by
  have le := stackSmall stack
  have ready := facts.ready dst first
  have ne := ready.imgs.distinct
  have im : Flow r s t (CopyWrites sp dst) := image.allow fun _ => copyExpand le
  have pre : Flow r k t (PrepMask sp dst src) := saved.join im
  have stack2 := stack.copy image
  have valid := (prepFd pre).valid facts.valid
  obtain ⟨u,done,gu,tail,child,ax⟩ := forkNew o pc gt (facts.live.flow pre) ne
    space (facts.inode.flow pre) (prepRefs pre) valid
  have stack3 := stack2.new tail facts.inode.hi
  have last : Flow r t u (NewMask sp dst (refsAddr (M r k) src)) := tail.allow fun _ => newExpand le
  have full : Flow r k u (ForkWrites (M r k) sp src) := (pre.join last).allow (by
    rintro z ((hs|hi)|hn)
    · exact .inl hs
    · exact .inr ⟨dst,first.1,ne,.inl hi⟩
    · exact .inr ⟨dst,first.1,ne,.inr hn⟩)
  obtain ⟨res,st⟩ := stack3.finish o done gu.sptr gu.r13 ax full
  obtain ⟨born,eq⟩ := forkBorn first ready.imgs facts.inode stack.hi saved fits im copied
    (last.trans (.plain st)) (child.still st facts.inode.hi)
  rw [eq] at res
  exact ⟨_,res,born⟩

end Channel
end JobChannel.HTTPS.Agent.Low
