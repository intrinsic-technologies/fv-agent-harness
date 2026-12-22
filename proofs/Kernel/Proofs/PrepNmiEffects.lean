import Kernel.Proofs.PrepNmiFlags
import Kernel.Proofs.PrepNmiFrame
import Kernel.Proofs.PrepPlanSafety

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev Normal (s : Cpu) := clearRep (clearResumeFlag s)

def deliveryBits (early : Bool) : Nat := if early then 2688 else 3152
def loads (early : Bool) : Nat := if early then 3 else 4

def enter (early : Bool) (s : Cpu) : Cpu :=
  {s with
    RIP := 0x207290
    Branch_Taken := true
    GPR := Vector.set s.GPR (gprIndex 4) (slot early 0)
    RFLAGS := clean s.RFLAGS
    external := pushed early s s.external
    oracle := oracleSkip s.oracle (deliveryBits early)
    traceEventsRev := List.replicate 5 ("isa.memory","store") ++
      List.replicate (loads early) ("isa.memory","load") ++ s.traceEventsRev
    Current_Event := .No_Event
    Event_Blocked := {s.Event_Blocked with NMI_BLOCKED := true}
    «Monitor::Is_Armed» := false
    «Monitor::Address» := 0
    «Monitor::Is_User_Monitor» := false
    Repeat_String_Operation := false
    Repeat_String_RF_Pending := false
    «MSRLIST::In_Process» := false
    Execution_Debug_Cause := .Debug_No_Exception
    «FRED::Event_Delivery_In_Progress» := false
    Concurrent_Exception := {s.Concurrent_Exception with valid := false}
    Default_Error_Code := 0
    Committed_To_Task_Switch := false
    Saving_Task_State_During_Task_Switch := false
    CET_Tracker_Updated := false}

def returnedCpu (x : X86.State Ram) (s : Cpu) : Cpu :=
  {s with
    RIP := x.RIP
    Next_IP := BitVec.add (BitVec.add s.RIP 1#64) 1#64
    SS := DescriptorRead.kss
    RFLAGS := expectedNmiSavedRflags x
    GPR := Vector.set s.GPR (gprIndex 4) (regRsp x)
    Branch_Taken := true
    oracle := oracleSkip s.oracle 4384
    traceEventsRev := List.replicate 7 ("isa.memory","load") ++ s.traceEventsRev
    Event_Blocked := {s.Event_Blocked with NMI_BLOCKED := false}
    Repeat_String_RF_Pending := false
    Execution_Debug_Cause := .Debug_No_Exception
    «FRED::Event_Delivery_In_Progress» := false
    Concurrent_Exception := {s.Concurrent_Exception with valid := false}
    Default_Error_Code := 0
    Committed_To_Task_Switch := false
    Saving_Task_State_During_Task_Switch := false
    CET_Tracker_Updated := false}

def pause (early : Bool) (a : Option AsyncSignal) (s : GrubBoot.State) : GrubBoot.State :=
  { cpu := enter early (raiseCpuSignal a s.cpu), pci := s.pci, index := s.index + 1 }

def resume (s : GrubBoot.State) (d : GrubBoot.State) (b : Option AsyncSignal) :
    GrubBoot.State :=
  { cpu := returnedCpu s.cpu (raiseCpuSignal b d.cpu), pci := d.pci, index := d.index + 1 }

structure RestoredRep (early : Bool) (s u : GrubBoot.State) : Prop where
  ip : u.cpu.RIP = s.cpu.RIP
  gpr : u.cpu.GPR = s.cpu.GPR
  flags : (Normal u.cpu).RFLAGS = (Normal s.cpu).RFLAGS
  frame : Frame (fun p => ¬ Scratch early p) s.cpu.external u.cpu.external
  pci : u.pci = s.pci
  index : u.index = s.index + 2
  exactCpu : ∃ a b, u.cpu = (resume s (pause early a s) b).cpu

structure Restored (early : Bool) (s u : GrubBoot.State) : Prop where
  ip : u.cpu.RIP = s.cpu.RIP
  gpr : u.cpu.GPR = s.cpu.GPR
  flags : u.cpu.RFLAGS = s.cpu.RFLAGS
  frame : Frame (fun p => ¬ Scratch early p) s.cpu.external u.cpu.external
  pci : u.pci = s.pci
  index : u.index = s.index + 2
  exactCpu : ∃ a b, u.cpu = (resume s (pause early a s) b).cpu

variable {e : PlatformEnv} {hw : GrubBoot.Hardware} {w : InitialWorld} {l : GrubBoot.Loader}
variable {s d : GrubBoot.State} {original : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem pause_move (early : Bool) (a : Option AsyncSignal) (active : GrubBoot.terminal s = false)
    (cpu : PrepPlan.cpuResult e hw a s = some (.next (pause early a s).cpu)) :
    PrepPlan.Move e hw a s (pause early a s) := by
  have log : NoPort s.cpu.traceEventsRev (pause early a s).cpu.traceEventsRev := by
    change NoPort _ (List.replicate 5 ("isa.memory","store") ++
      List.replicate (loads early) ("isa.memory","load") ++
      (raiseCpuSignal a s.cpu).traceEventsRev)
    rw [PrepPlan.raised_trace]
    cases early
    · exact ⟨["store","store","store","store","store","load","load","load","load"],rfl⟩
    · exact ⟨["store","store","store","store","store","load","load","load"],rfl⟩
  exact PrepPlan.Move.noPort active cpu log.empty.1 log.empty.2

omit [Kernel.Proofs.NetworkConfig] in
theorem resume_move (b : Option AsyncSignal) (active : GrubBoot.terminal d = false)
    (cpu : PrepPlan.cpuResult e hw b d = some (.next (resume s d b).cpu)) :
    PrepPlan.Move e hw b d (resume s d b) := by
  have log : NoPort d.cpu.traceEventsRev (resume s d b).cpu.traceEventsRev := by
    change NoPort _ (List.replicate 7 ("isa.memory","load") ++
      (raiseCpuSignal b d.cpu).traceEventsRev)
    rw [PrepPlan.raised_trace]
    exact ⟨List.replicate 7 "load",rfl⟩
  exact PrepPlan.Move.noPort active cpu log.empty.1 log.empty.2

omit [Kernel.Proofs.NetworkConfig] in
theorem pause_active (early : Bool) (a : Option AsyncSignal) (s : GrubBoot.State) :
    GrubBoot.terminal (pause early a s) = false := by
  change ((0x207290#64 == KernelLinkMap.pinned.kernelEntryPc) ||
    (0x207290#64 == KernelLinkMap.pinned.faultHaltPc)) = false
  decide

omit [Kernel.Proofs.NetworkConfig] in
theorem pause_ram (early : Bool) (a : Option AsyncSignal) (s : GrubBoot.State) :
    (pause early a s).cpu.external = pushed early s.cpu s.cpu.external := by
  rcases a with _ | (_ | _) <;> rfl

theorem pause_safe (safe : PrepPlan.Safe w l original s) (early : Bool) (a : Option AsyncSignal) :
    PrepPlan.Safe w l original (pause early a s) := by
  refine ⟨?_,show inText 0x207290 by unfold inText; decide,?_⟩
  · rcases a with _ | (_ | _) <;> exact safe.ring
  · rw [pause_ram]
    exact safeFrame safe.ram early s.cpu

theorem resume_safe (safe : PrepPlan.Safe w l original s)
    (hs : PrepPlan.Safe w l original d) (b : Option AsyncSignal) :
    PrepPlan.Safe w l original (resume s d b) := by
  refine ⟨?_,safe.text,?_⟩
  · rcases b with _ | (_ | _) <;> exact hs.ring
  · rcases b with _ | (_ | _) <;> exact hs.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem resume_event (early : Bool) (s : GrubBoot.State) (a b : Option AsyncSignal)
    (none : b = Option.none) :
    (resume s (pause early a s) b).cpu.Current_Event ≠ .NMI_Event := by
  subst b
  exact show Asynchronous_Event_Type.No_Event ≠ .NMI_Event from by intro h; cases h

omit [Kernel.Proofs.NetworkConfig] in
theorem restore_gpr (x : Cpu) (sp : Addr) :
    Vector.set (Vector.set x.GPR (gprIndex 4) sp) (gprIndex 4) (regRsp x) = x.GPR := by
  change Vector.set (Vector.set x.GPR 4 sp) 4 x.GPR[4] = _
  simp

omit [Kernel.Proofs.NetworkConfig] in
theorem restoredRep (early : Bool) (s : GrubBoot.State) (a b : Option AsyncSignal) :
    RestoredRep early s (resume s (pause early a s) b) := by
  refine ⟨rfl,?_,clean_saved s.cpu,?_,rfl,rfl,a,b,rfl⟩
  · rcases b with _ | (_ | _) <;> rcases a with _ | (_ | _) <;>
      exact restore_gpr s.cpu (slot early 0)
  · have keep : Frame (fun p => ¬ Scratch early p) s.cpu.external (pause early a s).cpu.external := by
      rw [pause_ram]
      exact frame _ _ _
    rcases b with _ | (_ | _) <;> exact keep

omit [Kernel.Proofs.NetworkConfig] in
theorem restored (early : Bool) (s : GrubBoot.State) (a b : Option AsyncSignal)
    (rep : s.cpu.Repeat_String_Operation = false) :
    Restored early s (resume s (pause early a s) b) := by
  have r := restoredRep early s a b
  refine ⟨r.ip,r.gpr,?_,r.frame,r.pci,r.index,r.exactCpu⟩
  change expectedNmiSavedRflags s.cpu = s.cpu.RFLAGS
  simp only [expectedNmiSavedRflags,rep,Bool.false_eq_true,ite_false]

end Kernel.Proofs.Direct.PrepNmi
