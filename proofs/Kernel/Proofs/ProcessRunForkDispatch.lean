import Kernel.Proofs.ProcessRunEarly
import Kernel.Proofs.SlotModelHistoryPid
import Kernel.Proofs.SysTransitionStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (procTF cell)
open Kernel.Proofs.Direct.SlotModel.SysTransition (CallFrame Origin Fresh number
  IssuedCall DispatchStep trapWord)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

slot_history Safe.routeFork
slot_history Safe.tail20836e

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k l n : Nat}
  {s : TraceStates} {b a d : PlatformState} {p : Fin 16} {ip : Addr} {x y z u : View}
  {owners : FsRun.Owners}

structure Routed (p : Fin 16) (x u : View) : Prop where
  target : u.pc = 0x2013f0
  fresh : ∃ y, Fresh p x y ∧ KeepsRegs [0,1,2,6,8,9] y.regs u.regs ∧
    u.ram = SysTransition.pushed y

theorem fork_route (o : Origin s j p ip x) (nr : regRax (s j).cpu = 22) :
    SysTransition.History.Safe.Proof 183 x (Routed p x) := by
  apply AvoidCert.bind (k := 21) (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.History.Safe.Route 0x2082af 0x20836e (number y) 10 :=
    num.symm ▸ SysTransition.History.Safe.routeFork
  apply AvoidCert.bind (k := 2) (SysTransition.History.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (SysTransition.History.Safe.tail20836e h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  exact ⟨pc,y,f,regs ▸ h.toArgs.restored,mem.trans h.mem⟩

theorem Routed.serviced (h : Routed p x u) (o : Origin s j p ip x)
    (mt : Direct.Matches u z) : ForkEntry p z ∧ CallFrame p x.ram z.ram ∧
    ∀ t, t < 22 → WordAt z.ram (cell (procTF p) t) (trapWord x.regs t) := by
  obtain ⟨pc,y,f,keep,eq⟩ := h
  have mem := mt.mem
  rw [eq] at mem
  have rg (i : Nat) (hi : i < 32) (ne : i ∉ [0,1,2,6,8,9]) : z.regs[i] = y.regs[i] := by
    rw [mt.regs]
    exact keep i hi ne
  have saved := f.afterPush.serviced o (z := z) mem (rg 4 (by decide) (by decide))
    (rg 3 (by decide) (by decide)) (rg 14 (by decide) (by decide)) (rg 15 (by decide) (by decide))
  refine ⟨⟨mt.pc.trans pc,(rg 7 (by decide) (by decide)).trans f.proc,saved.sp,saved.bx,
    saved.stride,by rw [← saved.sp]; exact saved.word,saved.ret.read,?_⟩,f.callFrame eq mt,saved.words⟩
  have fr : Frame RoleBytes (s j).cpu.external z.ram := saved.guards.mono fun _ hp => .inr hp
  exact (fr.load (n := 32) (role_inside p (by decide) (by decide))).trans
    ((field_load (s j) p (off := 688) (by decide)).trans (congrArg UInt32.toBitVec o.runnable))

structure AtFork (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (l : Nat) (d : PlatformState) : Prop where
  state : traceWith e sig b l = d
  covered : CoveredPrefix e sig b l
  selected : Selected w e p d
  roles : Roles (traceWith e sig b) l
  entry : ForkEntry p (view d)
  conditions : UserRun.Conditions w sig l d
  frame : CallFrame p (traceWith e sig b j).cpu.external d.cpu.external
  words : ∀ t, t < 22 → WordAt d.cpu.external (cell (procTF p) t)
    (trapWord (traceWith e sig b (j+1)).cpu.GPR t)
  dma : FlowCert.DmaBacked (traceWith e sig b (j+1)).cpu.external → FlowCert.DmaBacked d.cpu.external

end Kernel.Proofs.Direct.SlotModel.ProcessRun
