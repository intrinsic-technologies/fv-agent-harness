import Harness.Proofs.ProcessWorkRunOnward
import Harness.Proofs.ProcessWorkRunObserved
import Kernel.Proofs.ProcessFilesResult

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000
namespace Harness.Proofs.ProcessWorkRun
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.Harness Harness.Spec.Runtime Harness.Spec.Headline JobChannel.Gate
open Kernel.Spec.Guarantees
open ProcessView (Call Next nr)
open ToolsShared Harness.Proofs.ProcessDisclosure
open ProcessResults.Run (PartialPump PartialWait Opened)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {k n i j h l b : Nat} {f : Frame} {s t : CPU}
    {first fork w : ResultIO.Event} {a : Tools.Action} {tail attempts : List ResultIO.Event}

structure Waited (r : KernelRun) (b h : Nat) (w : ResultIO.Event) : Prop where
  after : b ≤ w.issue
  call : Call large r.state 1 w.issue
  next : Next r.state 1 w.issue w.resume
  high : w.resume ≤ h
  number : nr r.state w.issue = 24
  opts : (r.state w.issue).cpu.GPR[2] = 0
  pid : (r.state w.issue).cpu.GPR[7].toNat = (r.state b).cpu.GPR[0].toNat

private theorem positiveNat {x : BitVec 64} (positive : 0 < x.toInt) :
    x.toInt.toNat = x.toNat := by
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond] at positive ⊢
  split at positive
  · rename_i h
    rw [ite_eq_left h,Int.toNat_natCast]
  · omega

theorem waited (past : Past r k w.resume i f ((first :: fork :: tail) ++ attempts ++ [w]))
    (limit : w.resume ≤ h) (pub : ProcessView.Files.Applied r.state fork.issue b)
    (positive : 0 < (r.state b).cpu.GPR[0].toInt) (file : ResultIO.FileCall r k fork (.fork 0))
    (wait : ResultIO.Wait r (fork.code r).toNat w) : Waited r b h w := by
  obtain ⟨_,_,m,low,ap,ret,_⟩ := file
  have eq := Kernel.Proofs.Direct.ProcessFiles.unique pub ap
  subst m
  have order := (List.pairwise_append.mp past.calls.1).2.2 fork (by simp) w (by simp)
  obtain ⟨⟨_,_,_,issued⟩,next,_⟩ := past.calls.2.1 w (by simp)
  refine ⟨Nat.le_trans (Nat.le_of_lt low) order,issued,next,limit,wait.1,
    BitVec.eq_of_toNat_eq wait.2.2.1,?_⟩
  exact wait.2.1.trans (by rw [ResultIO.Event.code,← ret,positiveNat positive])

theorem Walk.waited (walk : Walk r k n h) (later : CommandRead r h)
    (user : FirstUser r.state k) (retained : Capture.PendingRetention r k n)
    (files : ProcessView.Files.History large r.state k (k+n))
    (drain : PartialPump r k n) (wait : PartialWait r k n) (tool : a.tool = .run)
    (entry : Entry s f a) (here : Here r k h i f [first] j t)
    (frame : ForkFrame r a s first t) (issued : ProcessTools.Issued r 1 j t)
    (before : j < h) (pub : ProcessView.Files.Applied r.state j b)
    (positive : 0 < (r.state b).cpu.GPR[0].toInt) : ∃ w, Waited r b h w := by
  obtain ⟨l,hi,next⟩ := walk.next here.active.user before
  have number : nr r.state j = 22 := by rw [nr,here.active.toSample.rax,frame.number]; rfl
  obtain ⟨v,reply,now⟩ := here.resume walk frame.request issued next hi (by intro; omega)
  let fork := ResultIO.Event.mk j l
  have live : onward r k h i f [first,fork] l v := ⟨now,by simp⟩
  have opening := walk.opening (s := s) (i := i) (f := f) (.inr later) tool
  have session := walk.pump (a := a) (i := i) (f := f) (.inr later) user retained
  obtain ⟨shut,u,_,held,parent,ds,id,file,_,num,fd⟩ :=
    (afterFork opening entry files frame.paired frame.parent frame.descriptors
      frame.number reply live).resolve_left (fun h => h)
  have pos : 0 < fork.code r := by
    obtain ⟨_,_,m,_,ap,ret,_⟩ := file
    have eq := Kernel.Proofs.Direct.ProcessFiles.unique pub ap
    subst m
    rw [ResultIO.Event.code,← ret]
    exact positive
  obtain ⟨row,made⟩ := frame.paired.created
  have opened : Opened r k row first fork shut :=
    ⟨frame.paired.pipe,frame.paired.free,made,file,num,fd,pos⟩
  obtain ⟨x,path,p,desc,same⟩ := toPump entry parent ds (by rw [id]; exact Int.le_of_lt pos)
  obtain ⟨m,_,pump⟩ := (opening.route held path).resolve_left (fun h => h)
  obtain ⟨reads,close,all,_,z,_,closed,q,_,_,pid,count,buf⟩ :=
    (drain session tool entry pump p opened (by rw [same,id]) desc.reader).resolve_left (fun h => h)
  have short : (all.take ResultIO.captureLimit).length ≤ ResultIO.captureLimit := by
    rw [List.length_take]; omega
  obtain ⟨retries,last,_,_,done,_,_,result,_⟩ :=
    (wait session entry closed q pos pid short count buf).resolve_left (fun h => h)
  exact ⟨last,ProcessWorkRun.waited done.1.past done.1.le pub positive file result⟩

end Harness.Proofs.ProcessWorkRun
