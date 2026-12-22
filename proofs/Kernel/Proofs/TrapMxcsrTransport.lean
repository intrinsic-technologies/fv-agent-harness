import Kernel.Proofs.SysTransitionRetryControl
import Kernel.Proofs.RegistryPCMx
import Kernel.Proofs.HighCertBook
import Kernel.Proofs.RegistryPCSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert)
open _root_.Kernel.Proofs.Direct.SlotModel.SysTransition (ControlStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l n : Nat}
  {a b c : PlatformState} {o : StepObs} {op : Form} {P : Addr → Prop} {Q : View → Prop}

def MxKeeps : Check := fun _ a c _ =>
  FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR

omit [Kernel.Proofs.NetworkConfig] in
theorem MxKeeps.ofEq (h : c.cpu.MXCSR = a.cpu.MXCSR) : MxKeeps k a c o := fun v => h ▸ v

omit [Kernel.Proofs.NetworkConfig] in
theorem MxKeeps.span (path : Span e sig MxKeeps k a l c)
    (v : FxState.ValidMXCSR a.cpu.MXCSR) : FxState.ValidMXCSR c.cpu.MXCSR :=
  path.fold (fun _ s => FxState.ValidMXCSR s.cpu.MXCSR) v fun _ _ _ _ prev _ h => h prev

omit [Kernel.Proofs.NetworkConfig] in
theorem MxKeeps.along {R : Check} (path : Span e sig R k a l c)
    (keep : ∀ {k a c o}, R k a c o → MxKeeps k a c o)
    (v : FxState.ValidMXCSR a.cpu.MXCSR) : FxState.ValidMXCSR c.cpu.MXCSR :=
  MxKeeps.span (path.map fun _ _ _ _ _ h => keep h) v

theorem Interruption.mxKeeps (h : Interruption w e sig k a c o) : MxKeeps k a c o :=
  .ofEq h.mxcsr

theorem _root_.Kernel.Proofs.Direct.SlotModel.HighCert.TrapWitness.mxKeeps
    {D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {pc : Addr}
    (h : HighCert.TrapWitness D J w e sig k a c o x pc op)
    (book : ∀ s : X86.State Unit, FxState.ValidMXCSR s.MXCSR → FxState.ValidMXCSR (op.book s).MXCSR) :
    MxKeeps k a c o := by
  intro v
  have eq : c.cpu.MXCSR = (op.book (eraseBus (input e (raiseSignal (sig k) a)))).MXCSR :=
    congrArg (·.MXCSR) h.book
  rw [eq]
  apply book
  have r : (eraseBus (input e (raiseSignal (sig k) a))).MXCSR = a.cpu.MXCSR := raised_mxcsr a (sig k)
  rw [r]
  exact v

abbrev MxControl (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.protect fun k a c o => ControlStep P w e sig k a c o ∧ c.cpu.MXCSR = a.cpu.MXCSR

theorem MxControl.protect (h : MxControl P w e sig k a c o) :
    Registry.PC.protect (ControlStep P w e sig) k a c o := ⟨h.1.1,h.2⟩

theorem MxControl.mx (h : MxControl P w e sig k a c o) : MxKeeps k a c o := .ofEq h.1.2

def MxCursor (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ UserRun.TrapBacked b.cpu.external ∧ Segments b ∧
    Kept a b ∧ DataKept a b ∧ Caches a b ∧ b.cpu.MXCSR = a.cpu.MXCSR ∧
    ∃ x, AvoidCert P (Registry.PC.Site Registry.PC.Mx.Fixed) n x Q ∧ Direct.Matches x (view b)

theorem mxNormal (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Normal e sig (MxControl P w e sig) (Resume.Eligible sig) (MxCursor P w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.original.site.stable mt guard
    obtain ⟨c,o,edge,ret,post,after,res,carry⟩ :=
      ordinary (op := op) h back clear (atSite.symm ▸ Site.ofSlot site.original.site) guard'
    have same : c.cpu.MXCSR = b.cpu.MXCSR := ret.mxcsrOf site.original.stable
    obtain ⟨t,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have control : RunControl b := ⟨fun _ => atSite.symm ▸ site.original.site.bytes.1,h.masked⟩
    refine ⟨n,c,o,rfl,edge,⟨⟨⟨⟨.inr ⟨op,ret⟩,issue.guarded svc stable (safe _)⟩,control⟩,same⟩,
        fun hit => site.skip (atSite.symm.trans hit)⟩,
      ⟨post,after,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        same.trans mx,_,cont _,(mt.apply _).trans res.ordinary⟩,carry⟩

theorem mxPauses (handler : Handler w e sig) (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Pauses e sig (MxControl P w e sig) (Resume.Eligible sig) (MxCursor P w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more go
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have eq : b.cpu.RIP = pc := mt.pc.trans hpc
      rw [eq]
      exact ⟨site.original.site.bytes.1,fun hit => site.skip (eq.symm.trans hit)⟩
  have before : RunControl b := ⟨fun _ => ip.1,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip.1 go
  have enter := (Interruption.enter p).mxcsr
  have leave := (Interruption.leave p).mxcsr
  exact ⟨_,c,Registry.PC.detour p.trip ip.2
      ⟨⟨(Interruption.enter p).guarded stable,before⟩,enter⟩
      ⟨⟨(Interruption.leave p).guarded stable,FaultDispatch.Journal.mid p⟩,leave⟩,
    ⟨p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,cache.trans p.caches,
      (leave.trans enter).trans mx,x,proof,mt.trans p.matchesView.ordinary⟩,p.consumes⟩

theorem followMxControl {x : View} (handler : Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Segments a)
    (stable : ∀ p, P p → Resume.StableByte w p)
    (proof : AvoidCert P (Registry.PC.Site Registry.PC.Mx.Fixed) n x Q)
    (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (MxControl P w e sig) n k a (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Segments c ∧ Kept a c ∧
        DataKept a c ∧ Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have start : MxCursor P w e a Q n k a := ⟨h,back,seg,.refl _,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := MxCursor P w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (mxNormal stable)
    (mxPauses handler stable) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,keep,data,cache,mx,y,fin,my⟩
  cases fin with
  | done out => exact ⟨post,bc,sc,keep,data,cache,mx,y,out,my⟩

end Kernel.Proofs.Direct.SlotModel.Trap
