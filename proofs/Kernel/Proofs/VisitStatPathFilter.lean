import Kernel.Proofs.VisitStatPathTick
import Kernel.Proofs.AssemblyLeafPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen LeafCert)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (fromGuard)
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev FilterBytes (p : Addr) : Prop := Window 0x62a9c0 22 p

def HistKeptF (p : Addr) : Prop := HistKept p ∨ FilterBytes p

instance : Direct.NetRun.DenialVisit.ProtectsRows HistKeptF :=
  ⟨fun q row => .inl (Direct.NetRun.DenialVisit.ProtectsRows.keep (P := HistKept) q row)⟩

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a c : PlatformState} {k l n : Nat} {o : StepObs} {x : View} {Q : View → Prop}
    {T : Check} {P : Addr → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem HistKeptF.input (q : Addr) (h : HistKeptF q) : Inputs q :=
  h.elim (SysTransition.History.protectedInput q)
    (fun f => SysTransition.Driver.Framed.Words.input q (.inr (.inr (.inr (.inr (.inr f))))))

omit [Kernel.Proofs.NetworkConfig] in
theorem fileLeafF (proof : SysTransition.Driver.Framed.Safe.Proof n x Q) :
    LeafCert HistKeptF n x Q := by
  have sub : ∀ p, Widen HistKeptF p → SysTransition.Driver.Framed.Protected p := by
    rintro p ((hist|filt)|extra)
    · exact .inl (.inl hist)
    · exact .inr (.inr (.inr (.inr (.inr (.inr filt)))))
    rcases fromGuard extra with guard | words
    · exact .inl (.inl (.inl (.inl guard)))
    · exact .inr words
  exact Fcntl.Quiet.sites (fun _ _ site =>
    ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩) (proof.mono sub)

theorem leafHistoryF (hit : Direct.NetRun.DenialVisit.Leaf HistKeptF w e sig k a c o) :
    Registry.PC.Avoid.Step HistKept w e sig k a c o := by
  obtain ⟨⟨log,skip⟩,_⟩ := hit
  exact ⟨log.mono fun _ h => .inl (.inl h),skip⟩

theorem Leaf.filter (sub : ∀ p, FilterBytes p → P p)
    (hit : Direct.NetRun.DenialVisit.Leaf P w e sig k a c o) :
    Frame FilterBytes a.cpu.external c.cpu.external :=
  hit.1.1.frame.mono fun _ hp => .inl (sub _ hp)

def PhysKeepF (p : Addr) : Prop := SysTransition.PhysKeep p ∨ FilterBytes p

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeepF.kstack (p : Addr) (hp : PhysKeepF p) : ¬ StackCopy.KStack p := by
  rcases hp with k | f
  · exact SysTransition.phys_kstack p k
  · have r : 0x62a9c0 ≤ p.toNat ∧ p.toNat < 0x62a9c0 + 22 := f
    unfold StackCopy.KStack
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeepF.lt32 (p : Addr) (hp : PhysKeepF p) : p.toNat < 2^32 := by
  rcases hp with k | f
  · exact k.lt32
  · have r : 0x62a9c0 ≤ p.toNat ∧ p.toNat < 0x62a9c0 + 22 := f
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Span.filter (per : ∀ {t x y o}, T t x y o → Frame FilterBytes x.cpu.external y.cpu.external)
    (span : Span e sig T k a l c) : Frame FilterBytes a.cpu.external c.cpu.external :=
  span.fold (fun _ z => Frame FilterBytes a.cpu.external z.cpu.external) (.refl _)
    fun _ _ _ _ prev _ s => prev.trans (per s)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
