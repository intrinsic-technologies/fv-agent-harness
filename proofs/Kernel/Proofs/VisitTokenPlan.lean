import Kernel.Proofs.VisitTokenBody
import Kernel.Proofs.VisitTokenMetadata
import Kernel.Proofs.VisitRandomCallLocalPlan
import Kernel.Proofs.ProcessSwitchTokenSpec

namespace Kernel.Proofs.Direct.SlotModel.TokenRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall CodeCheck)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep Pick)
open RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {j n : Nat}


open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver
open RandomRow (CallTick filter_input filter_outside filter_protected)
open RunGuardCold.Fresh (Replied)
variable [Kernel.Proofs.NetworkConfig]

/-- One call, from dispatch to the saved answer. Retaining the spans lets the
service proof recover the exact bytes without repeating the scheduler proof. -/
inductive Evidence (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (ip : Addr) : Addr → PlatformState → Prop where
  | saved {k l l2 l3 : Nat} {a c c2 d : PlatformState} {x : View}
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j 0 ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l c)
    (inp : EntryInputs w e c)
    (req : SysTransition.Token.Call (view a) (regRdi (traceWith e sig b j).cpu) x)
    (mt : Matches x (view c))
    (body : Span e sig (BodyStep (view c) w e sig) l c l2 c2)
    (res : HighCert.TrapResult (fun _ => False) w e c (SysTransition.Token.Outcome (view c)) c2)
    (reply : Span e sig (Framed.Step w e sig) l2 c2 l3 d) :
    Evidence w e sig b j ip (view c2).regs[0] d

def Saved (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j n : Nat) (ip : Addr) : Resume.Post := fun l d =>
  ∃ r cost, 0 < cost ∧ Pick w e sig b j n 0 ip r cost l d ∧
    UserResources w d ∧ Frame (FreshKeep 0) (traceWith e sig b j).cpu.external d.cpu.external ∧
    Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external d.cpu.external ∧
    Evidence w e sig b j ip r d

def WithCheck (extra P : Check) : Check := fun k a c o => P k a c o ∧ extra k a c o

def Started (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (ip : Addr) (active : Nat → Prop) (c0 : Nat) : Resume.Post := fun l c =>
  active l ∧ ∃ k a,
    Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    j+1+c0 ≤ k ∧ AtDispatchEntry w e sig b j 0 ip k a ∧
    Span e sig (SysTransition.History.Step w e sig) k a l c ∧ k+197 ≤ l ∧
    SlotModel.Selected w e 0 c ∧ Kept a c ∧ DataKept a c ∧
    ∃ x, SysTransition.Token.Call (view a) (regRdi (traceWith e sig b j).cpu) x ∧
      Matches x (view c)

/-- The same execution supports both the file metadata frame and the copy-site check. -/
theorem savedPlan (entry : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (extra : Check) (active : Nat → Prop)
    (start : ∃ c0, Resume.PlanCost e sig (WithCheck extra (Prefix w e sig)) (c0+197) (j+1)
      (traceWith e sig b (j+1)) (Started w e sig b j ip active c0))
    (protect : ∀ {l c nb R}, traceWith e sig b l = c → CoveredPrefix e sig b l → active l →
      Resume.PlanCost e sig (fun t a d o => BodyStep (view c) w e sig t a d o ∧
        StrongParkTick w e sig b t a d o) nb l c R →
      Resume.PlanCost e sig (WithCheck extra (fun t a d o => BodyStep (view c) w e sig t a d o ∧
        StrongParkTick w e sig b t a d o)) nb l c R)
    (answer : ∀ {l c cost}, traceWith e sig b l = c → CoveredPrefix e sig b l →
      Replied w e sig b j 0 ip l c → j+1+cost ≤ l →
      (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock →
      Resume.PlanCost e sig (WithCheck extra (Framed.Step w e sig)) 14 l c (fun l' d =>
        Pick w e sig b j n 0 ip (view c).regs[0] cost l' d ∧ UserResources w d ∧
        Frame (FreshKeep 0) (traceWith e sig b j).cpu.external d.cpu.external)) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (WithCheck extra (CallTick 0 w e sig b)) m (j+1)
      (traceWith e sig b (j+1)) (Saved w e sig b j n ip) := by
  have hw : valid w := entry.here.boot.1
  have he := call.env
  obtain ⟨c0,plan1⟩ := start
  have mem0 : restricted w (traceWith e sig b (j+1)).cpu.external :=
    (boot_restricted entry.here.boot).frame (entry.here.intact.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (plan1.history.map (Q := WithCheck extra (CallTick 0 w e sig b))
      fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩)
    (S := Saved w e sig b j n ip) (by
    rintro l c ⟨spanE,_,act,k,a,pre,lo0,ent,hist,lo,sel,kp,dk,x,req,mt⟩
    have inp := entryInputs call entry.src pre ent hist sel req mt
    obtain ⟨y,u,fresh,hd,regs,mem⟩ := req.saved
    have hm : restricted w c.cpu.external :=
      UserAlloc.Vm.restrictedSpan (model := b)
        ((pre.map fun _ _ _ _ _ s => ⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩).trans
          (hist.map fun _ _ _ _ _ s => (RunGuardCold.Altered.Step.ofHistory s).checked)) mem0
    obtain ⟨cv,atL,_⟩ := spanE.traced (b₀ := b) rfl entry.here.covered
    obtain ⟨nb,raw⟩ := bodyPlan (sig := sig) (l := l) hw he b inp sel.root hm
    have planb := protect atL cv act raw
    have carried := SysTransition.costCarry
      (X := fun _ z _ _ => UserRun.TrapBacked z.cpu.external)
      (H := fun _ z => UserRun.TrapBacked z.cpu.external) planb.history sel.memory.trap
      (fun _ hit cur => ⟨cur,SysTransition.TrapSecure.trapBacked
        (SysTransition.CodeCheck.control hit.1.1.checked.1).1 cur⟩)
    obtain ⟨m2,plan2⟩ := RunGuardCold.Cost.bindVariable
      (carried.history.map (Q := WithCheck extra (CallTick 0 w e sig b)) fun _ _ _ _ _ h =>
        ⟨.inr ⟨⟨h.1.1.1.checked,h.1.1.2⟩,h.2⟩,h.1.2⟩)
      (S := Saved w e sig b j n ip) (by
      rintro l2 c2 ⟨_,le,⟨⟨spanP,_,⟨⟨spanR,_,⟨⟨res,kc2⟩,_⟩⟩,_⟩⟩,_⟩⟩
      have body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l c l2 c2 :=
        spanP.map fun _ _ _ _ _ h => .inr (.inr h.1.2)
      have secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
          (RandomRun.UserWrite 0) w e sig) l c l2 c2 :=
        spanP.map fun _ _ _ _ _ h => (SysTransition.CodeCheck.control h.1.1.checked.1).1
      have mxB : FxState.ValidMXCSR c.cpu.MXCSR → FxState.ValidMXCSR c2.cpu.MXCSR :=
        RunGuardCold.mxcsrSpan spanR fun h => (SysTransition.CodeCheck.check (h.checked.1.widen h.checked.2)).1.2
      have rp := RandomRow.copyFinish entry.src call pre ent hist sel.ready sel.kernel kp dk fresh
        (mem.trans hd.mem) (by rw [regs]; exact hd.keep 3 (by decide) (by decide))
        (by rw [regs]; exact hd.keep 15 (by decide) (by decide)) mt (callFrame req mt)
        body secure mxB res (fun _ out =>
          ⟨⟨out.pc,out.sp,out.bx,out.bp,out.r12,out.r13,out.r14,out.r15⟩,protectedFrame out⟩) kc2
      have value : (view c2).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
        obtain ⟨_,_,_,_,_,_,z,out,rel,_⟩ := res
        have hv : (view c2).regs[0] = z.regs[0] := by rw [rel.regs]
        intro eq
        exact out.nonblocking (hv.symm.trans eq)
      have long : j+1+(c0+197) ≤ l2 := by omega
      have fJA : Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external a.cpu.external :=
        ent.frame.mono fun _ hp => filter_input hp
      have fAC : Frame (Window 0x62a9c0 22) a.cpu.external c.cpu.external :=
        (callFrame req mt).mono fun _ hp => ⟨filter_input hp,filter_outside 0 hp⟩
      have fCC : Frame (Window 0x62a9c0 22) c.cpu.external c2.cpu.external := by
        obtain ⟨_,_,_,_,_,_,z,out,rel,_⟩ := res
        exact ((protectedFrame (m := 0) out).mono fun _ hp => filter_protected (by decide) hp).trans
          (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ (filter_input hp))
      obtain ⟨cv2,at2,_⟩ := spanP.traced atL cv
      refine ⟨14,((answer at2 cv2 rp long value).history.map
        (Q := WithCheck extra (CallTick 0 w e sig b)) fun _ _ _ _ _ s => ⟨.inl (.inr s.1),s.2⟩).weaken ?_⟩
      rintro l3 d ⟨reply,_,pk,ures,keep⟩
      have fCD : Frame (Window 0x62a9c0 22) c2.cpu.external d.cpu.external :=
        reply.fold (fun _ z => Frame (Window 0x62a9c0 22) c2.cpu.external z.cpu.external) (.refl _)
          fun _ _ _ _ prev _ s => prev.trans s.1.configFrame
      exact ⟨_,_,by omega,pk,ures,keep,((fJA.trans fAC).trans fCC).trans fCD,
        .saved pre ent hist inp req mt spanR res (reply.map fun _ _ _ _ _ hit => hit.1)⟩)
    exact ⟨nb+m2,plan2⟩)
  exact ⟨c0+197+m,by omega,plan⟩

theorem metadataPlan (entry : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 36)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ProcessOutside.WithMetadata (CallTick 0 w e sig b))
      m (j+1) (traceWith e sig b (j+1)) (Saved w e sig b j n ip) := by
  obtain ⟨c0,first⟩ := entryMetadata call nr svc
  refine savedPlan entry call (fun _ a d _ => Frame FsRun.Metadata a.cpu.external d.cpu.external)
    (fun _ => True) ⟨c0,first.weaken fun h => ⟨trivial,h⟩⟩ ?_ ?_
  · exact fun _ _ _ h => h.map fun _ _ _ _ _ hit => ⟨hit,hit.1.metadata⟩
  · exact fun _ _ rp long value => answerMetadata call.env entry.here entry.src
      (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1 call rp long value

theorem tokenTypedLocal (entry : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 36)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ProcessOutside.WithMetadata (CallTick 0 w e sig b))
      m (j+1) (traceWith e sig b (j+1))
      (fun l d => ∃ r cost, 0 < cost ∧ Pick w e sig b j n 0 ip r cost l d ∧
        UserResources w d ∧ Frame (FreshKeep 0) (traceWith e sig b j).cpu.external d.cpu.external ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external d.cpu.external) := by
  obtain ⟨m,pos,path⟩ := metadataPlan entry call nr svc
  refine ⟨m,pos,path.weaken ?_⟩
  rintro _ _ ⟨r,cost,hc,pick,res,keep,filter,_⟩
  exact ⟨r,cost,hc,pick,res,keep,filter⟩

end Kernel.Proofs.Direct.SlotModel.TokenRow
