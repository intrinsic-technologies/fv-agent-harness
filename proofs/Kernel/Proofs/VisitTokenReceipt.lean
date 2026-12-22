import Kernel.Proofs.VisitTokenBody
import Kernel.Proofs.ProcessSwitchTokenSpec
import Kernel.Proofs.VisitTokenMetadata
import Kernel.Proofs.SysTransitionTokenBuffer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TokenRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable Kernel.Spec.Elf
open NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Token (Mapped Outcome)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c c2 d : PlatformState} {j n k l l2 l3 : Nat} {ip : Addr} {x z : View}

private theorem beforeRead (entry : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j 0 ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l c) :
    Frame (c6iMetalLayout.slotRange 0).contains (traceWith e sig b j).cpu.external c.cpu.external ∧
    Frame (c6iMetalLayout.slotTables 0).contains (traceWith e sig b j).cpu.external c.cpu.external ∧
    Frame (Fixed w) b.cpu.external c.cpu.external := by
  have hw : valid w := entry.here.boot.1
  have f : Frame (c6iMetalLayout.slotRange 0).contains
      (traceWith e sig b j).cpu.external a.cpu.external := by
    refine pre.fold (fun _ s => Frame (c6iMetalLayout.slotRange 0).contains
      (traceWith e sig b j).cpu.external s.cpu.external) ?_ ?_
    · rw [call.call.result]
      exact SysTransition.callSlot hw entry.src.user.cpu.conditions.precise e (sig j) n ip 0
    intro _ _ _ _ prev _ step
    rcases step.dispatch with db | op
    · exact prev.trans (ProcessRun.debug_slots db 0)
    · exact prev.trans ((ClockRow.checkedOutside op).mono (NanoTime.slot_outside hw 0))
  have through := ent.prefixOf (SysTransition.History.Step.path hist)
  have before : Frame BootPT.area (traceWith e sig b j).cpu.external a.cpu.external :=
    ent.frame.mono fun _ hp => Direct.Inputs.tables hp
  have fixed : Frame (Fixed w) b.cpu.external a.cpu.external :=
    pre.fold (fun _ s => Frame (Fixed w) b.cpu.external s.cpu.external)
      entry.here.intact.frame fun _ _ _ _ prev _ step => prev.trans step.dispatch.run.frame
  exact ⟨f.trans (through.slots 0),
    (before.trans through.tables).mono fun _ hp => (UserState.PageReads.slot hp).1,
    hist.fold (fun _ s => Frame (Fixed w) b.cpu.external s.cpu.external) fixed
      fun _ _ _ _ prev _ step => prev.trans step.request.kernel.run.frame⟩

private theorem afterRead (hw : valid w)
    (reply : Span e sig (SysTransition.Driver.Framed.Step w e sig) l2 c2 l3 d) :
    Frame (c6iMetalLayout.slotRange 0).contains c2.cpu.external d.cpu.external ∧
    Frame BootPT.area c2.cpu.external d.cpu.external := by
  have path := SysTransition.History.Step.path (SysTransition.Driver.Framed.Step.path reply)
  exact ⟨path.fold (fun _ s => Frame (c6iMetalLayout.slotRange 0).contains
    c2.cpu.external s.cpu.external) (.refl _) fun _ _ _ _ prev _ step =>
      prev.trans (step.slot hw 0),SysTransition.RequestStep.tables path⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem copyBytes {data : ByteArray} {dst : Addr}
    (available : SysTransition.Token.Available x.ram data)
    (out : SysTransition.Token.Complete x z) (good : SysTransition.Token.access x = 0)
    (dest : x.regs[6] = dst)
    (tables : Frame BootPT.area z.ram d.cpu.external)
    (bytes : Frame (c6iMetalLayout.slotRange 0).contains z.ram d.cpu.external) :
    ∀ i, i < data.size → userMappedByte d.cpu.external (dst.toNat+i) (baByte data i) 0 := by
  have keep : Frame (c6iMetalLayout.slotTables 0).contains x.ram d.cpu.external := by
    refine Frame.trans (m' := z.ram) (out.frame.mono ?_)
      (tables.mono fun _ hp => (UserState.PageReads.slot hp).1)
    intro p hp
    have := UserState.slot_tables hp
    refine ⟨?_,?_⟩
    · unfold SysTransition.Token.OffStack Window
      omega
    · intro slot
      have := UserState.slot_high slot
      omega
  intro i lt
  obtain ⟨p,addr,byte⟩ := out.bytes good i (by rw [available.count]; exact lt)
  rw [dest] at addr
  have walk : walkUserVa d.cpu.external (c6iMetalLayout.slotPml4 0) (dst.toNat+i) =
      walkUserVa x.ram (c6iMetalLayout.slotPml4 0) (dst.toNat+i) :=
    available.tree.holds.walk_frame keep _ _ _ _
  refine ⟨true,p,?_,(bytes p (userByteAddress_in_slot addr)).trans
    (byte.trans (available.bytes i lt))⟩
  unfold userByteAddress
  rw [walk]
  exact addr

/-- Account for the bytes actually written by the copy, including its surrounding system call
entry and return steps. A rejected length leaves all of slot zero unchanged. -/
theorem receipt (entry : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (mapped : Mapped (traceWith e sig b j).cpu.external (regRdi (traceWith e sig b j).cpu))
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j 0 ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l c)
    (inp : EntryInputs w e c)
    (req : SysTransition.Token.Call (view a) (regRdi (traceWith e sig b j).cpu) x)
    (mt : Matches x (view c))
    (spanR : Span e sig (BodyStep (view c) w e sig) l c l2 c2)
    (res : HighCert.TrapResult (fun _ => False) w e c (Outcome (view c)) c2)
    (reply : Span e sig (SysTransition.Driver.Framed.Step w e sig) l2 c2 l3 d) :
    ProcessSwitch.Token.Receipt w (traceWith e sig b j) (view c2).regs[0] d := by
  have hw : valid w := entry.here.boot.1
  obtain ⟨prev,tables,kept⟩ := beforeRead entry call pre ent hist
  obtain ⟨tail,endTables⟩ := afterRead hw reply
  have tree := entry.src.user.cpu.ready.slot.focus.tree
  have dest := (moved req mt).2
  have buf : Mapped (view c).ram (view c).regs[6] := by
    rw [dest]
    exact mapped.frame tree tables
  obtain ⟨_,_,_,_,_,_,z,out,matchZ,stable⟩ := res
  have high : Frame (c6iMetalLayout.slotRange 0).contains z.ram d.cpu.external :=
    (stable.mono fun p hp => (NanoTime.slot_outside hw 0 p hp).1).trans tail
  have finish : Frame BootPT.area z.ram d.cpu.external :=
    (matchZ.direct.mem.mono fun _ hp => Direct.Inputs.tables hp).trans endTables
  have key := inp.tables.boot.key
  obtain ⟨count,success,rejected⟩ := out.mapped hw key inp.memory.tree buf
  have value : (view c2).regs[0] = z.regs[0] := congrArg (·[0]) matchZ.regs
  refine ⟨by rw [value]; exact count,?_,?_⟩
  · intro fit
    obtain ⟨len,complete,good⟩ := success fit
    have available := SysTransition.Token.Available.boot entry.here.boot inp.tables.boot
      (fun p hp => kept p (.inr (.inl hp))) fit.2 inp.memory.tree
    exact ⟨by rw [value]; exact len,copyBytes available complete good dest finish high⟩
  rintro p ⟨slot,away⟩
  by_cases fit : 1 ≤ (w.payload 3).size ∧ (w.payload 3).size ≤ 1024
  · have path := spanR.map (Q := Precise (view c) w e sig) fun _ _ _ _ _ step => step.stores
    have body := SysTransition.Token.physicalSpan hw path
    refine (tail p slot).trans ((body p ⟨slot,?_⟩).trans (prev p slot))
    rintro ⟨offset,lt,addr⟩
    rw [dest] at addr
    change offset < (SysTransition.Token.size c.cpu.external).toNat at lt
    rw [SysTransition.Token.count hw key] at lt
    have walk : walkUserVa c.cpu.external (c6iMetalLayout.slotPml4 0)
          ((regRdi (traceWith e sig b j).cpu).toNat+offset) =
        walkUserVa (traceWith e sig b j).cpu.external (c6iMetalLayout.slotPml4 0)
          ((regRdi (traceWith e sig b j).cpu).toNat+offset) :=
      tree.holds.walk_frame tables _ _ _ _
    apply away
    refine ⟨offset,by rw [Nat.min_eq_left fit.2]; exact lt,?_⟩
    unfold userByteAddress
    rw [← walk]
    exact addr
  · have same : z.ram = c.cpu.external := rejected fit
    rw [same] at high
    exact (high p slot).trans (prev p slot)

end Kernel.Proofs.Direct.SlotModel.TokenRow
