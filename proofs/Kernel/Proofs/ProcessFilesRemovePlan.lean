import Kernel.Proofs.ProcessFilesRemoveEnter
import Kernel.Proofs.ProcessFilesRemoveRoute
import Kernel.Proofs.FamilyPathsRemoveHandlerFilter
import Kernel.Proofs.ProcessPathSemantics

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}
    {m : Ram} {rs : Regs}

def Returned (i : Fin 16) (rs : Regs) (x u : View) : Prop :=
  ∃ y, Matches y u ∧ (Refused rs x.ram y ∨
    Permitted i x ∧ Edited rs x.ram (inoWord x.ram).toNat y)

theorem Resolved.followExact (h : Resolved .unlink i rs m x)
    (filter : Frame (Window 0x62a9c0 22) m x.ram)
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0) (base : PlatformState)
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a) (ks : KernelState a)
    (hm : restricted w a.cpu.external) (mt : Matches x (view a))
    (bad : x.regs[0] ≠ 0 → x.regs[0].msb = true) :
    ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Returned i rs x (view c)) := by
  rcases h.unlinkRoute old uid bad with ⟨n,fail⟩ | ⟨ok,n,selected⟩
  · refine ⟨n,(pathWalkS (k := k) base handler rd ks hm mt fail).weaken ?_⟩
    rintro t b ⟨_,seg,_,y,⟨code,neg,result⟩,rel⟩
    have nb : code ≠ 0x4000000000000000 := by intro eq; rw [eq] at neg; contradiction
    exact ⟨seg,(result.resultF nb ⟨h.effect,filter⟩).actual rel,y,rel,.inl ⟨code,neg,result⟩⟩
  have path := pathWalkS (k := k) base handler rd ks hm mt selected
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Returned i rs x (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable path
  rintro t b ⟨_,seg,mem,y,⟨pc,sel⟩,rel⟩
  obtain ⟨cost,cert⟩ := sel.unlinkExact pc ok.lo ok.hi (h.effect.tables old) h.exit
  refine ⟨cost,(pathWalkS (k := t) base handler seg.ready seg.kernel mem rel cert).weaken ?_⟩
  rintro l c ⟨_,last,_,z,out,same⟩
  exact ⟨seg.trans last,(out.1.actual same).before ⟨h.effect,filter⟩,z,same,.inr ⟨ok,out⟩⟩

def Answer (a : PlatformState) (i : Fin 16) (rs : Regs) (m : Ram) (u : View) : Prop :=
  ∃ z, ProcessPath.Post a i 0x123fe40 (Kind.unlink.pc 42) z ∧
    Resolved .unlink i rs m z ∧ Returned i rs z u

theorem Call.planExact (h : Call .unlink i rs m x) (mt : Matches x (view a))
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (word : memLoad m 0x123ff18 64 = 0x200cae) (base : PlatformState)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (hm : restricted w a.cpu.external)
    (plan : ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a
      (fun t c => Resolve.CallResult w e sig k a 0x123fe40 (Kind.unlink.pc 42) t c ∧
        ∃ z, ProcessPath.Post a i 0x123fe40 (Kind.unlink.pc 42) z ∧ Matches z (view c))) :
    ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Answer a i rs m (view c)) := by
  obtain ⟨n,_,pre⟩ := plan
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Answer a i rs m (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable pre
  rintro j b ⟨res,y,post,same⟩
  have seg := FamilyFiles.resolveSegEnd base inputs.ready.world hm res
  have resolved := h.resolved mt word post.linked
  obtain ⟨r,tail⟩ := resolved.followExact (k := j) (h.filter mt post.linked) old uid base
    handler res.ready res.kernel res.memory same post.signed.bad
  exact ⟨r,tail.weaken fun out => ⟨seg.trans out.1,out.2.1,y,post,resolved,out.2.2⟩⟩

def Outcome (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (l : Nat) (h : PlatformState) (u : View) : Prop :=
  ∃ k a v, Span e sig (KernelChecked w e sig) l h k a ∧
    Call .unlink i (view h).regs (view h).ram v ∧ v.regs[6] = (view h).regs[6] ∧
    Matches v (view a) ∧ Answer a i (view h).regs (view h).ram u

theorem unlinkBody
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 14 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external)
    (resolve : ∀ {k : Nat} {a : PlatformState} {v : View},
      Call .unlink i (view h).regs (view h).ram v → Matches v (view a) →
      KernelHandler w e sig → FamilyFiles.ResolveInputs w e i a →
      KernelState a → restricted w a.cpu.external →
      ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun t c =>
        Resolve.CallResult w e sig k a 0x123fe40 (Kind.unlink.pc 42) t c ∧
        ∃ z, ProcessPath.Post a i 0x123fe40 (Kind.unlink.pc 42) z ∧ Matches z (view c))) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (BodyTick w e sig b) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Outcome w e sig i l h (view c)) := by
  have pc : (view h).pc = Kind.unlink.pc 0 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have old := entryTables src ent fresh hd mt rd
  have first := pathWalkS (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (enterUnlink (view h).flags entry.proc entry.sp entry.cap))
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (12+r) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Outcome w e sig i l h (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨12+r,by omega,pathTypedS b rd.world hm plan⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,z,⟨out,va⟩,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := out.planExact (k := t) rel old entry.uid entry.ret b handler inputs mem
    (resolve out rel handler inputs front.kernel mem)
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result,answer⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,t,c,z,steps,out,va,rel,answer⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
