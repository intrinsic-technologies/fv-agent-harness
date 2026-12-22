import Kernel.Proofs.VisitClockCallPlan
import Kernel.Proofs.NanoTimeStored
import Kernel.Proofs.NanoTimeFootprint
import Kernel.Proofs.NanoTimeReceipt
import Kernel.Proofs.ProcessRunCallReads
import Kernel.Proofs.SlotModelInterval

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessClock
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.Schedule (procTF)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (Pick)
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (Accepts ClockBase CopyOutcome Event Receipt
  Timespec OtherBytes selector destination)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c z : PlatformState} {j k l t q n cost : Nat} {i : Fin 16} {ip : Addr} {x : View}

theorem entryFrame {r : Addr}
    (pk : Pick w e sig b j n i ip r cost q z)
    (pre : Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (v : Fin 16) :
    Frame (c6iMetalLayout.slotRange v).contains (traceWith e sig b j).cpu.external a.cpu.external := by
  have hw := pk.entry.boot.1
  refine pre.fold (fun _ d => Frame (c6iMetalLayout.slotRange v).contains
    (traceWith e sig b j).cpu.external d.cpu.external) ?_ ?_
  · rw [pk.call.call.result]
    exact SysTransition.callSlot hw pk.caller.user.cpu.conditions.precise e (sig j) n ip v
  · intro _ _ _ _ prev _ step
    rcases step.dispatch with db | op
    · exact prev.trans (ProcessRun.debug_slots db v)
    · exact prev.trans ((ClockRow.checkedOutside op).mono (NanoTime.slot_outside hw v))

theorem replyFrame (hw : valid w)
    (reply : Span e sig (SysTransition.Driver.Framed.Step w e sig) t c q z) :
    Frame BootPT.area c.cpu.external z.cpu.external ∧
    ∀ v, Frame (c6iMetalLayout.slotRange v).contains c.cpu.external z.cpu.external := by
  have path := (SysTransition.Driver.Framed.Step.path reply).map
    (Q := SysTransition.RequestStep w e sig) fun _ _ _ _ _ h => h.request
  refine ⟨SysTransition.RequestStep.tables path,fun v => ?_⟩
  exact path.fold (fun _ d => Frame (c6iMetalLayout.slotRange v).contains c.cpu.external d.cpu.external)
    (.refl _) fun _ _ _ _ prev _ s => prev.trans (s.slot hw v)

theorem invalidReceipt (m : Nat)
    (pre : Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (entry : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) x)
    (sel : NanoTime.Sys.Selected i 0x123fed8 0x200cae x (view h))
    (bad : 1 < (view h).regs[6].toNat)
    (out : HighCert.KernelResult (fun _ => False) w e h
      (Direct.NanoTime.Sys.Invalid 0x200cae (view h)) c)
    (reply : Span e sig (SysTransition.Driver.Framed.Step w e sig) t c q z)
    (pk : Pick w e sig b j n i ip (view c).regs[0] cost q z) :
    Receipt e sig b j m q i z.cpu.external (memLoad z.cpu.external (procTF i + 112) 64) ∧
    ∀ v, Frame (c6iMetalLayout.slotRange v).contains (traceWith e sig b j).cpu.external z.cpu.external := by
  obtain ⟨_,_,_,_,y,invalid,mt,stable⟩ := out
  have hw := entry.selected.ready.world
  have slots := (replyFrame hw reply).2
  have dispatch := entry.prefixOf (SysTransition.History.Step.path hist)
  rw [invalid.ram] at stable
  have frame (v : Fin 16) := (((entryFrame pk pre v).trans (dispatch.slots v)).trans
    (stable.mono fun p hp => (NanoTime.slot_outside hw v p hp).1)).trans (slots v)
  have answer : memLoad z.cpu.external (procTF i + 112) 64 = y.regs[0] :=
    pk.post.answer.answer.words.result.read.trans (congrArg (·[0]) mt.regs)
  obtain ⟨_,id,_,_⟩ := fresh.user _ entry.origin.regs
  rw [sel.id,show selector x = _ from id] at bad
  rw [answer,invalid.ax]
  exact ⟨.invalid bad (frame i),frame⟩

theorem copyDetails {m p u duration : Nat} {d : PlatformState}
    (pre : Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (entry : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (delay : k+183 ≤ l)
    (fresh : SysTransition.Fresh i (view a) x)
    (sel : NanoTime.Sys.Selected i 0x123fed8 0x200cae x (view h))
    (valid : (selector x).toNat ≤ 1)
    (base : ClockBase e sig b m h.cpu.external)
    (lo : l+13 ≤ p) (hi : p+30+Direct.NanoTime.Sys.extra (view h) ≤ u)
    (event : Event e sig b p) (copied : u+duration ≤ t)
    (out : HighCert.KernelResult (fun _ => False) w e d
      (CopyOutcome i 0x123fed8 0x200cae x (e.clock.sample p)) c)
    (reply : Span e sig (SysTransition.Driver.Framed.Step w e sig) t c q z)
    (replied : t+14 ≤ q)
    (pk : Pick w e sig b j n i ip (view c).regs[0] cost q z) :
    (∀ v, v ≠ i → Frame (c6iMetalLayout.slotRange v).contains
      (traceWith e sig b j).cpu.external z.cpu.external) ∧
    let s := (traceWith e sig b j).cpu
    let r := memLoad z.cpu.external (procTF i + 112) 64
    Receipt e sig b j m q i z.cpu.external r ∧
      (r = 0 → j+197 ≤ p ∧ p+44 ≤ q ∧ Timespec e m p i (regRdi s) (regRsi s) z.cpu.external) := by
  obtain ⟨_,_,_,_,y,result,mt,stable⟩ := out
  obtain ⟨_,id,dst,_⟩ := fresh.user _ entry.origin.regs
  have hw := entry.selected.ready.world
  obtain ⟨tables,slots⟩ := replyFrame hw reply
  have after (v : Fin 16) : Frame (c6iMetalLayout.slotRange v).contains y.ram z.cpu.external :=
    (stable.mono fun p hp => (NanoTime.slot_outside hw v p hp).1).trans (slots v)
  have before (v : Fin 16) : Frame (c6iMetalLayout.slotRange v).contains
      (traceWith e sig b j).cpu.external x.ram :=
    (entryFrame pk pre v).trans (fresh.frame.mono fun _ hp => ClockRow.slot_outsideCall v hp)
  have answer : memLoad z.cpu.external (procTF i + 112) 64 = y.regs[0] :=
    pk.post.answer.answer.words.result.read.trans (congrArg (·[0]) mt.regs)
  have kept := (entry.frame.mono (Q := BootPT.area) fun _ h => Direct.Inputs.tables h).trans
    fresh.tables
  have allowed : NanoTime.Sys.Writable i x ↔
      Accepts (traceWith e sig b j).cpu.external i (regRsi (traceWith e sig b j).cpu) := by
    have pages := kept.mono (UserState.pages_area i)
    rw [← show destination x = _ from dst]
    change Accepts x.ram i (destination x) ↔ _
    exact ⟨fun h => h.frame fun p hp => (pages p hp).symm,fun h => h.frame pages⟩
  have elapsed : j+1 ≤ k := pre.fold (fun m _ => j+1 ≤ m) (Nat.le_refl _)
    fun _ _ _ _ prev _ _ => by omega
  have selectorOk : (regRdi (traceWith e sig b j).cpu).toNat ≤ 1 := by
    rw [← id]
    exact valid
  refine ⟨?_,?_⟩
  · intro v ne
    rcases result with ⟨_,ok⟩ | ⟨_,bad⟩
    · exact ((before v).trans (ok.others v ne)).trans (after v)
    · exact ((before v).trans (bad.slots v)).trans (after v)
  rcases result with ⟨good,ok⟩ | ⟨bad,err⟩
  · have clock : ClockBase e sig b m x.ram :=
      ⟨base.sample,sel.boot.symm.trans base.boot,sel.epoch.symm.trans base.epoch,
       sel.freq.symm.trans base.rate⟩
    have pt : Frame BootPT.area x.ram y.ram := ok.frame.mono fun _ hp =>
      NanoTime.Sys.ClockRow.high_intact (Direct.Inputs.tables hp) (by unfold BootPT.area at hp; omega)
    have tree := (entry.selected.image.slots i).frame ((fresh.tables.trans pt).mono
      (UserState.pages_area i))
    have data : Timespec e m p i (regRdi (traceWith e sig b j).cpu)
        (regRsi (traceWith e sig b j).cpu) y.ram := by
      intro d hd
      obtain ⟨pa,addr,byte⟩ := ok.written d hd
      rw [show destination x = _ from dst] at addr
      exact ⟨pa,addr,byte.trans (congrArg some (clock.field id p d))⟩
    have saved := data.frame tree ((mt.direct.mem.mono fun _ hp => Direct.Inputs.tables hp).trans
      tables) (after i)
    simp only [answer,ok.exit.ax]
    exact ⟨.ok selectorOk (allowed.mp good) (by omega) (by omega) event saved,
      fun _ => ⟨by omega,by omega,saved⟩⟩
  · simp only [answer,err.exit.ax]
    exact ⟨.fault selectorOk (fun h => bad (allowed.mpr h))
      (((before i).trans (err.slots i)).trans (after i)),fun h => by contradiction⟩

theorem journal {m p : Nat} {d : PlatformState}
    (entry : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (fresh : SysTransition.Fresh i (view a) x)
    (base : ClockBase e sig b m x.ram)
    (req : NanoTime.Sys.Request i 0x123fed8 0x200cae x (e.clock.sample p) (view d)) :
    let s := (traceWith e sig b j).cpu
    ∀ q v, Direct.UserCopy.Bulk.journal true (view d).ram i (destination x)
      (0x123fed8+16) (16 : Addr).toNat q v →
      NanoTime.Sys.Target s.external i e m (regRdi s) (regRsi s) q v := by
  intro s q v log
  obtain ⟨off,small,addr,byte⟩ := req.log log
  obtain ⟨_,id,dst,_⟩ := fresh.user _ entry.origin.regs
  refine ⟨p,off,small,?_,byte.trans (base.field id p off)⟩
  have pages : Frame (c6iMetalLayout.slotTables i).contains a.cpu.external x.ram :=
    fresh.tables.mono fun _ hp => (UserState.PageReads.slot hp).1
  have old : Frame (c6iMetalLayout.slotTables i).contains a.cpu.external s.external :=
    fun q hp => (entry.frame q (Direct.Inputs.tables (UserState.PageReads.slot hp).1)).symm
  have tree := (entry.selected.image.slots i).holds
  have walk : walkUserVa x.ram (c6iMetalLayout.slotPml4 i) ((regRsi s).toNat+off) =
      walkUserVa s.external (c6iMetalLayout.slotPml4 i) ((regRsi s).toNat+off) :=
    (tree.walk_frame pages _ _ _ _).trans (tree.walk_frame old _ _ _ _).symm
  unfold userByteAddress at addr
  rw [show destination x = regRsi s from dst,walk] at addr
  exact addr

theorem otherBytes {m : Nat} {ram : Ram} {id va : Addr} (hw : valid w)
    (path : Span e sig (NanoTime.Sys.ClockRow.PhysTickS (i ≠ 0)
      (NanoTime.Sys.Target ram i e m id va) w e sig) l h t c) :
    Frame (OtherBytes ram i va) h.cpu.external c.cpu.external := by
  refine path.fold (fun _ z => Frame (OtherBytes ram i va) h.cpu.external z.cpu.external)
    (.refl _) ?_
  intro _ _ _ _ prev _ step
  have tr := step.1.1.1.trace
  obtain ⟨r,ret,fr⟩ := RunService.cpu_frame (D := OtherBytes ram i va) tr.replays (by
    rintro p v hit ⟨⟨u,slot⟩,outside⟩
    have safe := NanoTime.slot_outside hw u p slot
    exact outside (tr.journal hit safe.2 safe.1.1).address)
  refine prev.trans (fr.trans (device_frame_on tr.edge ret tr.dma (SysTransition.trace_bar tr) ?_))
  rintro _ ⟨⟨u,slot⟩,_⟩ nic
  exact RunSecurity.nic_outside_slot hw nic u slot

theorem copyFrame {m : Nat}
    (pre : Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (entry : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l h)
    (body : Span e sig (NanoTime.Sys.ClockRow.PhysTickS (i ≠ 0)
      (NanoTime.Sys.Target (traceWith e sig b j).cpu.external i e m
        (regRdi (traceWith e sig b j).cpu) (regRsi (traceWith e sig b j).cpu)) w e sig) l h t c)
    (reply : Span e sig (SysTransition.Driver.Framed.Step w e sig) t c q z)
    (pk : Pick w e sig b j n i ip (view c).regs[0] cost q z) :
    let s := (traceWith e sig b j).cpu
    Frame (OtherBytes s.external i (regRsi s)) s.external z.cpu.external := by
  have hw := entry.selected.ready.world
  have dispatch := entry.prefixOf (SysTransition.History.Step.path hist)
  have slots := (replyFrame hw reply).2
  rintro s p hp
  obtain ⟨v,slot⟩ := hp.1
  exact (slots v p slot).trans ((otherBytes hw body p hp).trans
    (((entryFrame pk pre v).trans (dispatch.slots v)) p slot))

end Kernel.Proofs.Direct.SlotModel.ProcessClock
