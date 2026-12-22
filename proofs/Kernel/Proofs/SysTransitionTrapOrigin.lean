import Kernel.Proofs.SysTransitionTrapCode
import Kernel.Proofs.SysTransitionReturn
import Kernel.Proofs.SlotModelReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n i : Nat} {b c : PlatformState} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {Kc : Check} {I : Resume.Post} {Q : View → Prop} {x : View}

def CodeCursorK (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (Kc : Check) (start : PlatformState)
    (I : Resume.Post) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => HighCert.Ready w e b ∧ Trap.Segments b ∧ Kept start b ∧ DataKept start b ∧
    Trap.Caches start b ∧ Direct.HighCert.Backing start.cpu.external b.cpu.external ∧ I i b ∧
    (∃ x, TrapCode D J w e sig Kc n x Q ∧ HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external) ∧ Direct.SysTransition.kernelCode b.cpu.CS

theorem codeNormalK {start : PlatformState} (safe : Direct.HighCert.Protects w J)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I) :
    Resume.Normal e sig (CodeCheck D J w e sig Kc) (Resume.Eligible sig)
      (CodeCursorK D J w e sig Kc start I Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨h,seg,prior,data,cache,back,inv,⟨x,proof,hx,fr⟩,code⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @step n x _ pc op site pub skip kc ip guard cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨c,o,step,post,carry⟩ := HighCert.trapOrdinary h clear site ip hx guard
    have live := step.live safe pub
    obtain ⟨inv',rel,frame⟩ := step.result live policy inv fr
    have trace : HighCert.TrapSecure D J w e sig i b c o := .issue step live
    have atSite : b.cpu.RIP = pc := hx.pc.trans ip
    have control : RunControl b := ⟨fun _ => by rw [atSite]; exact site.bytes.1,h.masked⟩
    exact ⟨n,c,o,rfl,trace.edge,⟨⟨⟨trace,control⟩,kc step⟩,fun hit => skip (atSite.symm.trans hit)⟩,
      ⟨post,step.segments seg,prior.trans step.kept,data.trans step.data,
        cache.trans step.caches,fun p hp => trace.present p (back p hp),inv',
        ⟨_,cont (reading e sig op i b) step.recorded,rel,frame⟩,by rw [step.cacheEq.1]; exact code⟩,carry⟩

theorem codePausesK {start : PlatformState} (handler : Trap.Handler w e sig)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I)
    (pause : ∀ {k a c o}, Trap.Interruption w e sig k a c o → Kc k a c o) :
    Resume.Pauses e sig (CodeCheck D J w e sig Kc) (Resume.Eligible sig)
      (CodeCursorK D J w e sig Kc start I Q) (fun n => n = 0) := by
  rintro n i b ⟨h,seg,prior,data,cache,back,inv,⟨x,proof,hx,fr⟩,_⟩ more go
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b := by
    cases proof with
    | done => exact (more rfl).elim
    | @step _ _ _ pc _ site _ skip _ hpc _ _ =>
      have eq : b.cpu.RIP = pc := hx.pc.trans hpc
      refine ⟨?_,fun hit => skip (eq.symm.trans hit)⟩
      rw [eq]
      exact site.bytes.1
  have before : RunControl b := ⟨fun _ => ip.1,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h.toReady seg ip.1 go
  obtain ⟨post,keep,inv',res⟩ := HighCert.Guarded.trapResume p h policy inv
  exact ⟨_,c,Registry.PC.detour p.trip ip.2
      ⟨⟨.pause (.enter p),before⟩,pause (.enter p)⟩
      ⟨⟨.pause (.leave p),FaultDispatch.Journal.mid p⟩,pause (.leave p)⟩,
    ⟨post,p.segments,prior.trans p.kept,data.trans p.data,cache.trans p.caches,
      fun q hq => keep _ (back q hq),inv',⟨x,proof,hx.trans res,fr.trans p.trip.restore.frame⟩,
      .inl p.cs⟩,p.consumes⟩

theorem followCodeK (proof : TrapCode D J w e sig Kc n x Q)
    (handler : Trap.Handler w e sig) (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (same : HighCert.Matches D x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : Direct.HighCert.Protects w J)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, Trap.Interruption w e sig k a c o → Kc k a c o)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    Resume.PlanCost e sig (CodeCheck D J w e sig Kc) n i b
      (fun j c => (I j c ∧ HighCert.TrapResult D w e b Q c) ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  have start : CodeCursorK D J w e sig Kc b I Q n i b :=
    ⟨ready,seg,.refl _,.refl _,.refl _,fun _ h => h,inv,⟨x,proof,same,fr⟩,kc⟩
  refine .segment (Inv := CodeCursorK D J w e sig Kc b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (codeNormalK safe policy)
    (codePausesK handler policy pause) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,cache,back,inv',⟨y,fin,rel,frame⟩,kc'⟩
  cases fin with
  | done result => exact ⟨⟨inv',post,sc,kept,data,cache,back,y,result,rel,frame⟩,kc'⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem segments_kept (s : UserInstr.Segments b.cpu) (dk : DataKept b c) : UserInstr.Segments c.cpu :=
  ⟨by rw [dk.ds]; exact s.ds,by rw [dk.es]; exact s.es,by rw [dk.fs]; exact s.fs,
    by rw [dk.gs]; exact s.gs,by rw [dk.fs]; exact s.fsBase,by rw [dk.gs]; exact s.gsBase,
    by rw [dk.ds]; exact s.dsRole,by rw [dk.es]; exact s.esRole,by rw [dk.fs]; exact s.fsRole,
    by rw [dk.gs]; exact s.gsRole⟩

theorem KernelState.ofTrapResult (state : KernelState b) (res : HighCert.TrapResult D w e b Q c)
    (kc : Direct.SysTransition.kernelCode c.cpu.CS) : KernelState c :=
  ⟨kc,res.2.2.2.2.1.ss state.ss,segments_kept state.data res.2.2.2.1⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
