import Kernel.Proofs.NicAdminMacTrapRxCheck
import Kernel.Proofs.SysTransitionTrapOrigin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Nat} {b : PlatformState} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {Kc P : Check} {R : Resume.Post} {x : View} {pc : Addr} {op : Form}

structure AtStore (D : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (start : PlatformState) (x : View) (a : PlatformState) : Prop where
  ready : HighCert.Ready w e a
  seg : Trap.Segments a
  kept : Kept start a
  data : DataKept start a
  caches : Trap.Caches start a
  backing : Direct.HighCert.Backing start.cpu.external a.cpu.external
  same : HighCert.Matches D x (view a)
  frame : Frame (Resume.StableByte w) x.ram a.cpu.external
  code : Direct.SysTransition.kernelCode a.cpu.CS

private inductive OnePosition (pre post : Resume.Post) : Nat → Nat → PlatformState → Prop
  | before {i a} : pre i a → OnePosition pre post 1 i a
  | after {i a} : post i a → OnePosition pre post 0 i a

theorem followStore {start : PlatformState}
    (handler : Trap.Handler w e sig) (safe : Direct.HighCert.Protects w J)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D (fun _ _ => True))
    (site : HighCert.Origin D J x pc op) (pub : HighCert.PublicAt w D x op)
    (ip : x.pc = pc) (guard : op.guard x)
    (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc) (rx : pc ≠ FsRun.lm.rxCopyEntryPc)
    (initial : AtStore D w e start x b)
    (pause : ∀ {k a c o}, Trap.Interruption w e sig k a c o → Kc k a c o ∧ P k a c o)
    (issue : ∀ {k a c o}, Span e sig (Trap.Interruption w e sig) i b k a →
      Edge e sig k a c o → HighCert.TrapWitness D J w e sig k a c o x pc op →
      AtStore D w e start ((op.eval x (reading e sig op k a)).apply x) c →
      Kc k a c o ∧ P k a c o ∧ R (k+1) c) :
    Resume.PlanCost e sig (fun k a c o =>
      CodeCheck D J w e sig (WithRx Kc) k a c o ∧ P k a c o) 1 i b R := by
  let before : Resume.Post := fun k a =>
    AtStore D w e start x a ∧ Span e sig (Trap.Interruption w e sig) i b k a
  refine .segment (Inv := OnePosition before R) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) (a := 1)
    (.before ⟨initial,.zero _ _⟩) ?_ ?_ id (fun h => h) (fun h => h) ?_
  · rintro _ k a pos more blocked
    cases pos with
    | after _ => exact (more rfl).elim
    | before here =>
      obtain ⟨h,path⟩ := here
      have raised := h.ready.raise (sig k)
      have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
        fun p => blocked ⟨p,raised.free,raised.run.movss⟩
      obtain ⟨c,o,step,post,carry⟩ := HighCert.trapOrdinary h.ready clear site ip h.same guard
      have live := step.live safe pub
      obtain ⟨_,rel,frame⟩ := step.result live policy trivial h.frame
      have trace : HighCert.TrapSecure D J w e sig k a c o := .issue step live
      have atSite : a.cpu.RIP = pc := h.same.pc.trans ip
      have control : RunControl a := ⟨fun _ => by rw [atSite]; exact site.bytes.1,h.ready.masked⟩
      obtain ⟨kc,edge,done⟩ := issue path trace.edge step
        ⟨post,step.segments h.seg,h.kept.trans step.kept,h.data.trans step.data,
          h.caches.trans step.caches,fun p hp => trace.present p (h.backing p hp),rel,frame,
          by rw [step.cacheEq.1]; exact h.code⟩
      exact ⟨0,c,o,rfl,trace.edge,⟨⟨⟨⟨trace,control⟩,kc,.inl (fun hit => rx (atSite.symm.trans hit))⟩,
        fun hit => skip (atSite.symm.trans hit)⟩,edge⟩,.after done,carry⟩
  · rintro _ k a pos more go
    cases pos with
    | after _ => exact (more rfl).elim
    | before here =>
      obtain ⟨h,path⟩ := here
      have atSite : a.cpu.RIP = pc := h.same.pc.trans ip
      have text : inText a.cpu.RIP := by rw [atSite]; exact site.bytes.1
      have control : RunControl a := ⟨fun _ => text,h.ready.masked⟩
      obtain ⟨_,d,c,o,r,p⟩ := handler h.ready.toReady h.seg text go
      obtain ⟨post,keep,_,res⟩ := HighCert.Guarded.trapResume p h.ready policy trivial
      have mid : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by rw [p.trip.delivery.rip]; decide
      have en : Trap.Interruption w e sig k a d o := .enter p
      have lv : Trap.Interruption w e sig (k+1) d c r := .leave p
      have withP : Resume.Detour e sig (fun l y z r =>
          CodeCheck D J w e sig (WithRx Kc) l y z r ∧ P l y z r) k a (k+2) c :=
        p.trip.detour
          ⟨⟨⟨⟨.pause en,control⟩,(pause en).1,.inl (fun hit => rx (atSite.symm.trans hit))⟩,
            fun hit => skip (atSite.symm.trans hit)⟩,(pause en).2⟩
          ⟨⟨⟨⟨.pause lv,FaultDispatch.Journal.mid p⟩,(pause lv).1,.inl mid⟩,
            by unfold Registry.PC.skip; rw [p.trip.delivery.rip]; decide⟩,(pause lv).2⟩
      exact ⟨_,c,withP,.before ⟨⟨post,p.segments,h.kept.trans p.kept,h.data.trans p.data,
        h.caches.trans p.caches,fun q hq => keep _ (h.backing q hq),h.same.trans res,
        h.frame.trans p.trip.restore.frame,.inl p.cs⟩,
        (path.snoc p.trip.enter en).snoc p.trip.leave lv⟩,p.consumes⟩
  · rintro _ _ _ rfl pos
    cases pos with
    | after done => exact done

end Kernel.Proofs.Direct.SlotModel.SysTransition
