import Kernel.Proofs.FsRecoverySysCloseDispatch
import Kernel.Proofs.SysTransitionTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat same_entry)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved)
open Kernel.Proofs.Direct.FsRun (Balanced Ends RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n : Ram} {i q : Fin 16} {d f : Fin 32} {j : Fin 128}
  {s bp bx dest ksz : Addr} {words nk : Nat} {x y z : View}

open X86 Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Layout
open Kernel.Proofs.Direct.FsRun (Records TableBytes)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes field_load role_inside)
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin AnswerAt stateCell)
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {t : TraceStates} {k pos : Nat} {ip : Addr} {b c : PlatformState} {u : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem tables_outside {p : Addr} (h : TableBytes p) (i : Fin 16) :
    SysTransition.OutsideCall i p := by
  unfold SysTransition.OutsideCall OutsideTF Window
  rw [procTF_nat]
  rcases h with (h|h) | ⟨q,h⟩ | ⟨j,h⟩ | ⟨r,h⟩
  all_goals first | omega | (unfold Window at h; omega)

theorem fresh_ready (o : Origin t k i ip u) (fresh : Fresh i u y) :
    memLoad y.ram (stateCell i) 32 = 1 := by
  rw [SysTransition.state_field]
  have fr := (o.guards.trans fresh.guards).mono (Q := RoleBytes) fun _ h => .inr h
  exact (fr.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).trans
    ((field_load (t k) i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec o.runnable))

structure Scheduled (w : InitialWorld) (t : TraceStates) (k : Nat) (i : Fin 16)
    (ip : Addr) (u : View) (c : PlatformState) : Prop where
  origin : Origin t k i ip u
  tables : RuntimeTables w c.cpu.external
  execution : ∃ y x v z : View, Fresh i u y ∧ SysTransition.Handler y 5 0x200cae x ∧
    x.regs[6] = regRdi (t k).cpu ∧ Exit x i 0x123ff18 0x200cae poolWords v ∧
    z.ram = memStore v.ram (SysTransition.raxCell i) (result x i) ∧ Matches z (view c) ∧
    AnswerAt t k i u (result x i) (view c)

theorem scheduled (o : Origin t k i ip u) (fresh : Fresh i u y)
    (done : Dispatched w i u y z) (mt : Matches z (view c)) :
    Scheduled w t k i ip u c := by
  obtain ⟨x,v,h,_,exit,ram,words⟩ := done.execution
  have fd : x.regs[6] = SysTransition.saved y 0x248 := (h.args 0).2.1
  refine ⟨o,done.tables.frame (mt.mem.mono fun _ hp => Records.input hp),
    y,x,v,z,fresh,h,fd.trans (fresh.user _ o.regs).2.1,exit,ram,mt,
    ⟨mt.pc.trans done.pc,by rw [mt.regs,done.sp],by rw [mt.regs,done.tf],?_⟩,
    words.transfer mt.mem,?_⟩
  · exact (mt.mem.load (by direct_bounds)).trans done.ret
  · exact o.guards.trans (done.guards.trans (mt.mem.mono fun _ hp => hp.input))

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
