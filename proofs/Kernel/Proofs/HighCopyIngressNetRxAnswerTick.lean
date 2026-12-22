import Kernel.Proofs.HighCopyIngressNetRxRest
import Kernel.Proofs.RunServiceBellState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition
open Direct.NetRun.DenialVisit (PhysicalEntry Transfer)
open Kernel.Proofs.Checked.Ena
open Direct.IngressFilter (tcpLoopPCs roundPCs callPCs validPCs verdictPCs guardPCs seedPCs
  tcpFoldPCs finishPCs)
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k h : Nat} {o : StepObs} {f : ByteArray}
  {pkt : RxCompletion} {live : List RxCompletion} {pc : Addr} {ps : List Addr}

structure RxAnswerTick (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  files : RunGuardCold.AnswerChannels.Fixed k a c o
  tables : UserRun.TableFrame a c
  mx : c.cpu.MXCSR = a.cpu.MXCSR
  prior : UserRun.Prior sig k a → UserRun.Prior sig (k+1) c

omit [Kernel.Proofs.NetworkConfig] in
theorem RxTrack.answer (s : RxTrack w e sig k a c o) : RxAnswerTick sig k a c o :=
  ⟨s.files,s.tables,s.mx,fun _ => s.prior⟩

theorem rxAnswerConditions (path : Span e sig (RxAnswerTick sig) i a j c)
    (old : UserRun.Conditions w sig i a) (sel : SlotModel.Selected w e 0 c) :
    UserRun.Conditions w sig j c := by
  have mx := path.fold (fun _ z => z.cpu.MXCSR = a.cpu.MXCSR) rfl
    (fun _ _ _ _ prev _ s => s.mx.trans prev)
  have prior := path.fold (fun k z => UserRun.Prior sig k z) old.prior
    (fun _ _ _ _ old _ s => s.prior old)
  have tabs := path.fold (fun _ z => UserRun.TableFrame a z) (Frame.refl _)
    (fun _ _ _ _ prev _ s => prev.trans s.tables)
  refine ⟨⟨sel.ready.present,sel.ready.precise⟩,⟨?_,?_,?_⟩,prior,tabs.gdt old.gdt⟩
  · rw [sel.kernel.ss]; rfl
  · rw [sel.kernel.ss]; rfl
  · rw [mx]; exact old.mxcsr

theorem netReplyTransfer {H : Invariant} {r : Addr}
    (ent : PhysicalEntry H w e sig b j 0)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (actual : traceWith e sig b k = c)
    (ans : ScheduledAnswer w e (traceWith e sig b) j 0 r c)
    (held : ∀ v : Fin 16, v ≠ 0 → Frame (Schedule.HeldBytes v)
      (traceWith e sig b j).cpu.external c.cpu.external) :
    Transfer (traceWith e sig b) j k := by
  subst c
  rintro v (refusal|⟨wait,away⟩) _
  · exact (refusal.2.1 svc).elim
  have ne : v ≠ 0 := by
    intro eq
    subst v
    exact away ⟨ent.src.user.cpu.ready.slot.user.cpl,ent.src.user.cpu.ready.slot.active⟩
  refine ⟨fun user => ?_,fun _ => ⟨?_,wait.2.held (held v ne)⟩⟩
  · have bad := ans.selected.ready.core.priv.symm.trans user.1
    contradiction
  · refine (ProcessRun.field_load _ v (off := 688) (by decide)).trans ?_
    refine (congrArg UInt32.toBitVec (ans.state v)).trans ?_
    exact (ProcessRun.field_load _ v (off := 688) (by decide)).symm.trans wait.1

theorem rxPrefixAnswer (hw : valid w) (edge : Edge e sig k a c o)
    (s : Driver.Framed.Prefix w e sig k a c o) : RxAnswerTick sig k a c o := by
  rcases s with entry | st
  · have p : PidStep w e sig k a c o := .inl entry.1.1
    have physical := entry.1.1.1.1.1
    exact ⟨⟨.inl p.roleFrame,p.skip,p.files⟩,p.dispatch.descriptors,physical.mxcsr,physical.prior⟩
  · exact (RxTrack.history hw edge st.1.1.1).answer

omit [Kernel.Proofs.NetworkConfig] in
theorem rxAnswerFiles (fr : Frame Direct.Inputs a.cpu.external c.cpu.external)
    (skip : Registry.PC.skip a) : RunGuardCold.AnswerChannels.Fixed k a c o := by
  have keep := fr.mono (Q := Registry.PC.Journal.kept) fun _ hp => Registry.PC.Journal.kept_input hp
  exact ⟨.inl (keep.mono fun _ hp => .inl hp),skip,keep.mono fun _ hp => .inr hp⟩

theorem RxSqTick.answer (s : RxSqTick w e sig k a c o) : RxAnswerTick sig k a c o := by
  refine ⟨rxAnswerFiles s.frame s.skip,s.secure.kernel.descriptors,?_,fun _ => s.secure.prior⟩
  cases s.site with
  | issue wit site _ => exact wit.mxcsrOf site.stable
  | enter _ p => exact (KernelInterruption.enter p).mxcsr
  | leave _ p => exact (KernelInterruption.leave p).mxcsr

omit [Kernel.Proofs.NetworkConfig] in
theorem rxLoopSkip (n : Nat) : KernelLinkMap.pinned.execCloexecPc ∉ tcpLoopPCs n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | n+2 =>
      intro hit
      rw [tcpLoopPCs,List.mem_append] at hit
      exact hit.elim (by decide : KernelLinkMap.pinned.execCloexecPc ∉ roundPCs) (ih n (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem rxFilterSkip (n : Nat) : KernelLinkMap.pinned.execCloexecPc ∉ callPCs n := by
  unfold callPCs
  split
  · unfold validPCs verdictPCs
    intro hit
    simp only [List.mem_append] at hit
    rcases hit with bad | (bad | bad | bad | bad) | bad
    · exact (by decide : KernelLinkMap.pinned.execCloexecPc ∉ guardPCs) bad
    · exact (by decide : KernelLinkMap.pinned.execCloexecPc ∉ seedPCs) bad
    · exact (by decide : KernelLinkMap.pinned.execCloexecPc ∉ [0x20772a,0x20772e,0x207734]) bad
    · exact rxLoopSkip _ bad
    · exact (by decide : KernelLinkMap.pinned.execCloexecPc ∉ tcpFoldPCs) bad
    · exact (by decide : KernelLinkMap.pinned.execCloexecPc ∉ finishPCs) bad
  · decide

theorem RxFilterCursor.skip (cur : RxFilterCursor w e sig b i d h pkt live f (pc :: ps) k a) :
    a.cpu.RIP ≠ KernelLinkMap.pinned.execCloexecPc := by
  obtain ⟨pre,eq⟩ := cur.suffix
  intro hit
  apply rxFilterSkip f.size
  rw [eq,← hit,cur.run.erase.current.1]
  exact List.mem_append_right _ List.mem_cons_self

theorem RxFilterTick.skip (s : RxFilterTick w e sig b i d h pkt live f k a c o) :
    a.cpu.RIP ≠ KernelLinkMap.pinned.execCloexecPc := by
  cases s with
  | issue cur _ _ | enter cur _ _ => exact cur.skip
  | leave _ p _ => rw [p.trip.delivery.rip]; decide

theorem RxFilterTick.answer (s : RxFilterTick w e sig b i d h pkt live f k a c o)
    (hw : valid w) : RxAnswerTick sig k a c o := by
  refine ⟨rxStableFiles hw s.skip s.stable,s.checked.kernel.descriptors,?_,fun _ => s.checked.prior⟩
  cases s with
  | issue _ issued _ =>
    obtain ⟨_,_,wit,stamp,_⟩ := issued.site
    obtain ⟨_,book⟩ := stamp.book
    exact wit.mxcsr book
  | enter _ p _ => exact (KernelInterruption.enter p).mxcsr
  | leave _ p _ => exact (KernelInterruption.leave p).mxcsr

theorem RxBellTick.mxcsr (s : RxBellTick w e sig b h pkt live k a c o) :
    c.cpu.MXCSR = a.cpu.MXCSR := by
  rcases s.kernel with irq | ⟨_,_,_,done⟩
  · exact irq.mxcsr
  let x := raiseSignal (sig k) a
  letI : Bindings := bindAt e x
  have ready := done.before.raise (sig k)
  obtain ⟨_,r,site,ip,reg⟩ := done.site
  obtain ⟨v,hv,bk,_⟩ := site.raw (ready.live.cpuInput done.clear) ready.maps.mapping ready.mem
    ((raised_fields (sig k) a).2.2.2.2.2.1.trans ip) (by
      change (view (raiseSignal (sig k) a)).reg r = _
      rw [view_raise]
      exact reg)
  obtain ⟨t,issue,rfl,_⟩ := done.bus
  have eq := RunSecurity.bus_unique issue.step (show BusStep e x v from hv)
  subst v
  exact Eq.trans (congrArg (·.MXCSR) bk) ((record_mxcsr _ _ _ _).trans (raised_mxcsr a (sig k)))

theorem RxBellTick.answer (s : RxBellTick w e sig b h pkt live k a c o) (hw : valid w) :
    RxAnswerTick sig k a c o := by
  have step : RunService.ReplaceStep w e sig k a c o := .inr s.kernel
  refine ⟨rxAnswerFiles (s.frame hw) ?_,step.descriptors,s.mxcsr,fun _ => step.prior⟩
  unfold Registry.PC.skip
  cases s with
  | issue ip _ _ _ _ | enter ip _ => rw [ip]; decide
  | leave _ p => rw [p.trip.delivery.rip]; decide

end Kernel.Proofs.Direct.SlotModel.NetRow
