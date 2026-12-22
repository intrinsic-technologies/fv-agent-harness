import Kernel.Proofs.ProcessRunKillVictimHandler
import Kernel.Proofs.ProcessRunKillVictimExit
import Kernel.Proofs.PrepMsrKillEntry

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep Origin OrdinaryAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n : Nat}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {s : TraceStates} {x : View} {t : Nat}

theorem ordinary_table {y : View} (args : OrdinaryAt s j i x y) :
    TableEq (s j).cpu.external (killStack y.regs y.ram) (entryAddr i) := by
  have fk := killStack_frame y.regs y.ram
  have word : ∀ (a : Fin 16) (off : Nat), 688 ≤ off → off ≤ 712 →
      memLoad (killStack y.regs y.ram) (fieldAddr a off) 32 =
        memLoad (s j).cpu.external (fieldAddr a off) 32 := by
    intro a off lo hi
    have inside := role_inside a lo hi
    refine (fk.load (n := 32) (inside.mono fun q hq => ?_)).trans
      (args.guards.load (n := 32) (inside.mono fun _ hp => .inr hp))
    obtain ⟨k,win⟩ := hq
    have kk := k.isLt
    unfold Window at win ⊢
    omega
  refine ⟨fun k hk => ⟨?_,?_,?_⟩,?_⟩
  · rw [state_word _ hk,state_word _ hk]
    exact (word ⟨k,hk⟩ 688 (by omega) (by omega)).symm
  · unfold pidAt
    rw [show scanRow k + 0x20d4c4 = fieldAddr ⟨k,hk⟩ 692 from row_field hk 4 (by omega)]
    exact (word ⟨k,hk⟩ 692 (by omega) (by omega)).symm
  · rw [parent_word _ hk,parent_word _ hk]
    exact (word ⟨k,hk⟩ 696 (by omega) (by omega)).symm
  · exact (word i 692 (by omega) (by omega)).symm

variable [Kernel.Proofs.NetworkConfig]

theorem kill_victim_routed (o : Origin s j i ip x) (nr : regRax (s j).cpu = 26)
    (h : VictimCallAt s j i t) :
    SysTransition.History.Safe.Proof (victimCost s j) x (fun z => ∃ y, OrdinaryAt s j i x y ∧
      ∃ base, ScanBase y.regs base ∧ VictimCall base (killStack y.regs y.ram) t z) := by
  obtain ⟨nine,good,vt⟩ := h
  unfold victimCost
  refine AvoidCert.bind (Kill.routed o nr) fun u ⟨y,f,body⟩ => ?_
  have args := f.ordinaryAt o body (.refl u)
  have T := ordinary_table args
  have pc : u.pc = 0x201d80 := by rw [args.pc,nr]; rfl
  have r6 : u.regs[6] = (s j).cpu.GPR[7] := args.first
  have r2 : u.regs[2] = (s j).cpu.GPR[6] := args.second
  have r7 : u.regs[7] = entryAddr i := args.proc
  have pid6 : u.regs[6].setWidth 32 = (s j).cpu.GPR[7].setWidth 32 := by rw [r6]
  rw [T.loop_cost 16 0 (by omega),
    T.out_cost (c := fun _ => 12) (c' := fun _ => 12) (fun _ _ => rfl) 16 0 (by omega),← pid6]
  have caller : Inside Direct.Inputs (u.regs[7] + 0x2b4) 4 := by
    rw [r7]
    exact ProcessRun.proc_input i (off := 0x2b4) (n := 4) (by decide)
  have vt' : Victim (killStack u.regs u.ram) (u.regs[6].setWidth 32) u.regs[7] u.regs[2] t := by
    rw [pid6,r7,r2]
    exact T.victim vt
  exact (victim_handler pc args.sp (r2.trans nine) (by rw [r6]; exact good) caller vt').weaken
    fun z hz => ⟨u,args,hz⟩

end Kernel.Proofs.Direct.SlotModel.ProcessKill
