import Kernel.Proofs.ProcessFilesDomainRmdirEdit
import Kernel.Proofs.PrepMapSeekEntry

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
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

variable {P : Ram → Prop} {m : Ram} {rs : Regs}
variable (read : ∀ {r t}, Frame Direct.FsRun.Records r t → P r → P t)
  (erase : ∀ {r n : Ram} {v : Nat} {bp : Addr}, 4 ≤ v → v < 256 → P r →
    Direct.FsRecovery.Inode.Effects Direct.FsRun.poolWords v (putRam r v) 0x123fef8 bp n →
    n = SlotModel.FsRecovery.Inode.output (putRam r v) 0x123fef8 bp v → P n)

include read erase in
private theorem Resolved.followIndex (h : Resolved .rmdir i rs m x)
    (prior : P x.ram)
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0) (base : PlatformState)
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a) (ks : KernelState a)
    (hm : restricted w a.cpu.external) (mt : Matches x (view a)) :
    ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResult rs m (view c) ∧ P c.cpu.external) := by
  rcases h.rmdirPaths (P := P) old uid prior with ⟨n,fail⟩ | ⟨n,j,lo,hi,selected⟩
  · refine ⟨n,(pathWalkS (k := k) base handler rd ks hm mt fail).weaken ?_⟩
    rintro t b ⟨_,seg,_,y,⟨result,kept⟩,rel⟩
    exact ⟨seg,result.actual rel,read (rel.mem.mono fun _ hp => hp.input) kept⟩
  have path := pathWalkS (k := k) base handler rd ks hm mt selected
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResult rs m (view c) ∧ P c.cpu.external) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable path
  rintro t b ⟨_,seg,mem,y,⟨pc,sel⟩,rel⟩
  obtain ⟨cost,cert⟩ := sel.rmdirIndex erase pc lo hi (h.effect.tables old) h.exit prior
  refine ⟨cost,(pathWalkS (k := t) base handler seg.ready seg.kernel mem rel cert).weaken ?_⟩
  rintro l c ⟨_,last,_,z,⟨out,kept⟩,same⟩
  exact ⟨seg.trans last,(out.actual same).before h.effect,
    read (same.mem.mono fun _ hp => hp.input) kept⟩

include read erase in
private theorem Call.planIndex (h : Call .rmdir i rs m x) (prior : P m) (mt : Matches x (view a))
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (word : memLoad m 0x123ff18 64 = 0x200cae) (base : PlatformState)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResult rs m (view c) ∧ P c.cpu.external) := by
  obtain ⟨n,_,pre⟩ := h.resolveS (k := k) mt handler inputs ks hm
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResult rs m (view c) ∧ P c.cpu.external) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable pre
  intro j b res
  have seg := FamilyFiles.resolveSegEnd base inputs.ready.world hm res.original
  obtain ⟨y,post,same⟩ := res.result
  have resolved := h.resolved mt word post
  have fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m y.ram := by
    refine (h.frame.mono ?_).trans ((mt.mem.mono fun _ h => h.1).trans (post.frame.mono ?_))
    · intro p hp
      have outside := hp.2
      unfold pathScratch Window at outside
      unfold Window
      omega
    · intro p hp
      have outside := hp.2
      unfold pathScratch Window at outside
      unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
      rw [mt.regs,h.path,h.name,h.dir,h.ino]
      unfold Window
      simp only [BitVec.reduceToNat]
      omega
  have keep : P y.ram := by
    refine read (fr.mono ?_) prior
    intro p hp
    refine ⟨hp.input,?_⟩
    unfold pathScratch Window
    unfold Direct.FsRun.Records at hp
    omega
  obtain ⟨r,tail⟩ := resolved.followIndex read erase (k := j) keep old uid base handler res.ready
    res.kernel res.memory same
  exact ⟨r,tail.weaken fun out => ⟨seg.trans out.1,out.2⟩⟩

include read erase in
theorem rmdirBodyIndex (prior : P h.cpu.external)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y Kind.rmdir.number 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (BodyTick w e sig b) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        P c.cpu.external) := by
  have pc : (view h).pc = Kind.rmdir.pc 0 := mt.pc.trans (hd.pc.trans rfl)
  have handler : KernelHandler w e sig := kernelHandler call.env
  have old := entryTables src ent fresh hd mt rd
  have first := pathWalkS (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (enter .rmdir (view h).flags entry.proc entry.sp entry.cap))
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (12+r) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        P c.cpu.external) by
    obtain ⟨r,plan⟩ := this
    exact ⟨12+r,by omega,pathTypedS b rd.world hm plan⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,z,out,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := out.planIndex read erase (k := t) prior rel old entry.uid entry.ret b handler inputs
    front.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result,kept⟩
  exact ⟨result.endAt (front.trans rest),result.value,kept⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
