import Kernel.Proofs.AssemblyDriverFramedNetwork

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {j k l n m nr : Nat} {ip : Addr} {o : StepObs} {H : Invariant} {R : Resume.Post}

def Prefix (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => TrapLanding.Debug.Visits.DriverPC.Guard e sig
    (TrapLanding.Debug.Logged.Checked w e sig) k a c o ∨ Step w e sig k a c o

theorem Prefix.passive (hw : valid w) (s : Prefix w e sig k a c o) :
    NetRow.PassiveTick w e sig b k a c o :=
  s.elim (NetRow.entryPassive hw) fun h => Checked.Step.passive hw h.1

theorem Prefix.frame (s : Prefix w e sig k a c o) :
    Frame Words a.cpu.external c.cpu.external :=
  s.elim (fun h => (entryFrame h).mono Words.input) fun h => h.2.1

theorem Prefix.interval (path : Span e sig (Prefix w e sig) k a l c) :
    Frame Words a.cpu.external c.cpu.external :=
  path.fold (fun _ y => Frame Words a.cpu.external y.cpu.external) (.refl _)
    fun _ _ _ _ fr _ tick => fr.trans tick.frame

theorem Prefix.counters (path : Span e sig (Prefix w e sig) k a l c) :
    Frame RunService.CounterBytes a.cpu.external c.cpu.external :=
  (Prefix.interval path).mono fun _ hp => .inr (.inr (.inr (.inr (.inl hp))))

theorem Prefix.requestSpan (hw : valid w) (cov : CoveredPrefix e sig b k)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k nr)
    (path : Span e sig (Prefix w e sig) k (traceWith e sig b k) l (traceWith e sig b l)) :
    Transport.request FsRun.lm pin (traceWith e sig b) j l nr := by
  let I := fun t x => CoveredPrefix e sig b t ∧ traceWith e sig b t = x ∧
    Transport.request FsRun.lm pin (traceWith e sig b) j t nr
  suffices h : I l (traceWith e sig b l) from h.2.2
  refine path.fold I ⟨cov,rfl,req⟩ ?_
  rintro t x y o ⟨cv,atT,live⟩ edge tick
  obtain ⟨next,atC,atO⟩ := edge.actual atT cv
  subst x y o
  obtain ⟨_,_,_,_,guard,root,kernel⟩ := Prefix.passive (b := b) hw tick
  exact ⟨next,rfl,request_next live guard root kernel⟩

theorem Prefix.rows (s : Prefix w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) o) :
    RowsAt e sig b k := by
  have file (q : Addr) (row : BootRows q) : Registry.fileBytes q := by
    have := row.bounds
    exact .inr ⟨by omega,by omega⟩
  rcases s with pre | dispatch
  · refine RowsAt.frame ((entryFrame pre).mono fun q row =>
      Registry.PC.Journal.kept_input (.inr (file q row))) ?_
    rintro p ⟨_,pc,ptr,next⟩
    have phys : TrapLanding.Debug.Physical w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) o :=
      pre.1.1.1.1.1
    rcases phys with step | ⟨_,db,_⟩
    · rcases step.step with (irq | ⟨_,ret⟩) | ⟨_,_,r⟩
      · exact ProcessPipeCall.pauseNotStore irq (.inl ⟨pc,next⟩)
      · obtain ⟨q,v,mem,row⟩ := head_logged (p := p) ret.before ret.clear pc ptr
        exact pre.1.2 q v mem (.inr ⟨p,row⟩)
      · rw [r.registers.2.1] at next
        exact absurd next (by decide)
    · rw [db.rip] at pc
      exact absurd pc (by decide)
  · refine RowsAt.frame (dispatch.1.1.1.files.mono file) ?_
    rintro p ⟨_,pc,ptr,next⟩
    exact kernel_noHead (p := p) dispatch.1.1.1.request.kernel
      (dispatch.2.2.imp_right fun log q v mem row => log.2 q v mem ⟨p,row⟩) pc ptr next

theorem Prefix.effects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (s : Prefix w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (access : PassiveAccess e sig b k)
    (extra : H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))) :
    PassiveEffects H w e sig b k := by
  obtain ⟨_,_,pc,_,guard,_⟩ := Prefix.passive (b := b) hb.1 s
  have fr := s.frame
  refine ⟨⟨fun _ eq => (pc eq).elim,access,?_,?_,Prefix.rows s⟩,?_,guard.mono (fun _ h => .inr h),?_,extra⟩
  · rcases s with st | st
    · exact st.io b
    · exact (kernel_guard hb rfl edge st.1.1.1.request.kernel).2
  · exact fr.mono fun _ h => .inr (.inr (h.imp_right fun adm => .inl adm))
  · exact fr.mono fun _ h => .inr (.inl h)
  · exact fr.mono fun _ h => .inl h

theorem networkPlan (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (raw : regRax (traceWith e sig b j).cpu = 34 ∨ regRax (traceWith e sig b j).cpu = 35) :
    ∃ cost, (cost = 195 ∨ cost = 208) ∧
      Resume.PlanCost e sig (Prefix w e sig) cost (j+1) (traceWith e sig b (j+1))
      (fun l c => Frame RunService.CounterBytes (traceWith e sig b (j+1)).cpu.external c.cpu.external ∧
        Span e sig (Prefix w e sig) (j+1) (traceWith e sig b (j+1)) l c ∧
        ∃ k a, AtDispatchEntry w e sig b j 0 ip k a ∧ k+195 ≤ l ∧
        SlotModel.Selected w e 0 c ∧ Kept a c ∧ DataKept a c ∧
        ∃ z, (∃ y, Fresh 0 (view a) y ∧
          SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae z ∧
          z.regs[7] = 0x20d210 ∧ z.regs[6] = regRdi (traceWith e sig b j).cpu ∧
          z.regs[2] = regRsi (traceWith e sig b j).cpu) ∧ Matches z (view c)) := by
  obtain ⟨cost,len,first⟩ := call.entryDriverChecked
  refine ⟨cost+195,by omega,?_⟩
  apply (first.history.map (Q := Prefix w e sig) fun _ _ _ _ _ s => .inl s).bind (m := 195)
  rintro k a ⟨before,_,ent⟩
  apply ((networkPrefix ent call.env svc raw).map
    (Q := Prefix w e sig) fun _ _ _ _ _ s => .inr s).weaken
  rintro l c ⟨after,lo,sel,kp,dk,z,run,mt⟩
  have span := (before.map (Q := Prefix w e sig) fun _ _ _ _ _ u => .inl u).trans
    (after.map (Q := Prefix w e sig) fun _ _ _ _ _ u => .inr u)
  exact ⟨Prefix.counters span,span,k,a,ent,lo,sel,kp,dk,z,run,mt⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed
