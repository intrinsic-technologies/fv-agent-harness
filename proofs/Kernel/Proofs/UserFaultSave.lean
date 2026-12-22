import Kernel.Proofs.UserFaultFinish
import Kernel.Proofs.UserFaultExit
import Kernel.Proofs.NmiVectorRun

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option pp.structureInstances false
set_option pp.maxSteps 350

def image (s : BusCpu) (debug : Bool) (flags ip : Addr) (push : Bool) (code : BitVec 32) :
    Payload :=
  .ofState s debug flags ip (if push then some (code.zeroExtend 64) else none)

def beforeSave (s : BusCpu) (err : BitVec 32) : BusCpu :=
  {s with Default_Error_Code := err
          oracle := oracleSkip s.oracle 1472
          traceEventsRev := List.replicate 4 ("isa.memory","load") ++ s.traceEventsRev}

theorem beforeSave_eq (s : BusCpu) (err : BitVec 32) :
    beforeSave s err = {Nmi.gateReads s with Default_Error_Code := err} := by
  simp only [beforeSave,Nmi.gateReads,dataAccess,afterLinear,oracleSkip_oracleSkip]
  rfl

variable {s : BusCpu} {event : Vectored_Event_Type}

theorem saved (commit : s.Committed_To_Task_Switch = false)
    (v : Fin 32) (d : Payload) (ss : Segment) (err : BitVec 32) :
    finished (d.pushed (beforeSave s err) d.count) ss d.sp (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) =
      {vectorEnd s v d with SS := ss} := by
  rw [d.eq]
  simp only [finished,beforeSave,oracleSkip_oracleSkip,vectorEnd,commit]

theorem extend_error (s : BusCpu) (code : BitVec 32) :
    (Std.Bits.Zero_Extend (source_size := 32) code 64 : Walk.Action Addr).run s =
      (.ok (code.zeroExtend 64),s) := by
  rw [stdZeroExtend_eq_pure (n := 32) code (by decide)]
  rfl

variable [inst : Bindings]

noncomputable def save64 (event : Vectored_Event_Type) (gate ss : Segment)
    (top flags ip : Addr) (push : Bool) (code : BitVec 32) (rip : Addr) : Walk.Action Unit := do
  let mut sp := top
  sp := (← Push_Stack ss sp kcs 64 64 (← Std.Bits.Zero_Extend (source_size := 16)
    (← get).SS.selector 64) false)
  sp := (← Push_Stack ss sp kcs 64 64 (← RSP) false)
  sp := (← Push_Stack ss sp kcs 64 64 flags false)
  sp := (← Push_Stack ss sp kcs 64 64 (← Std.Bits.Zero_Extend (source_size := 16)
    (← get).CS.selector 64) false)
  sp := (← Push_Stack ss sp kcs 64 64 ip false)
  if push then
    sp := (← Push_Stack ss sp kcs 64 64 (← Std.Bits.Zero_Extend (source_size := 32) code 64) false)
  finish event gate ss sp rip ip

theorem save_run (hc : RunNmi.Access inst s) (back : UserRun.TrapBacked s.external.ram)
    (priv : s.CPL = 0 ∨ s.CPL = 3) (ev : Synchronous event)
    (gate ss : Segment) (hss : ss.is_stack = some true)
    (debug : Bool) (flags ip : Addr) (push : Bool) (code : BitVec 32)
    (rip : Addr) (low : rip.toNat < 2^32) :
    let d := image s debug flags ip push code
    (save64 event gate ss (d.pos 0) flags ip push code rip).run s =
      (.ok (),finished (d.pushed s d.count) ss d.sp rip) := by
  intro d
  have count : d.count ≤ 6 := by unfold Payload.count; split <;> decide
  have hz := (d.ready hc back _ count).1
  have cp : (d.pushed s d.count).CPL = 0 ∨ (d.pushed s d.count).CPL = 3 := by
    rw [d.eq]; exact priv
  have done := finish_run hz.machine cp ev gate ss hss d.sp rip ip low
  unfold save64
  spec_bind_with (get_run s)
  spec_bind_with (Nmi.extended s s.SS.selector)
  spec_bind_with (d.push hc back hss 0 (by decide))
  spec_bind_with (Nmi.rstack (d.pushed s 1))
  spec_bind_with (d.push hc back hss 1 (by decide))
  spec_bind_with (d.push hc back hss 2 (by decide))
  spec_bind_with (get_run (d.pushed s 3))
  spec_bind_with (Nmi.extended (d.pushed s 3) s.CS.selector)
  spec_bind_with (d.push hc back hss 3 (by decide))
  spec_bind_with (d.push hc back hss 4 (by decide))
  cases push
  · exact done
  · spec_bind_with (extend_error (d.pushed s 5) code)
    spec_bind_with (d.push hc back hss 5 (by decide))
    exact done

theorem before_access (hc : RunNmi.Access inst s) (err : BitVec 32) :
    RunNmi.Access inst (beforeSave s err) := by
  have h := hc.machine
  exact ⟨⟨⟨h.cr0,h.pat,h.deft,h.fixed,h.base,h.mask⟩,h.env,h.cr4,h.nxe,h.lme,h.lma,h.cr3⟩,
    hc.flat,hc.cpl,hc.debug,hc.boot,hc.root⟩

theorem save (hc : RunNmi.Access inst s) (back : UserRun.TrapBacked s.external.ram)
    (commit : s.Committed_To_Task_Switch = false)
    (priv : s.CPL = 0 ∨ s.CPL = 3) (ev : Synchronous event)
    (gate ss : Segment) (hss : ss.is_stack = some true)
    (debug : Bool) (flags ip : Addr) (push : Bool) (code err : BitVec 32)
    (v : Fin 32) (low : (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v).toNat < 2^32) :
    (save64 event gate ss (if debug then 0x1220000 else 0x1240000)
      flags ip push code (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v)).run (beforeSave s err) =
        (.ok (),{vectorEnd s v (image s debug flags ip push code) with SS := ss}) := by
  rw [← saved commit v _ ss err]
  have hr := save_run (before_access hc err) back priv ev gate ss hss debug flags ip push code _ low
  dsimp only at hr
  rw [show image (beforeSave s err) debug flags ip push code = image s debug flags ip push code
    from rfl] at hr
  exact hr

end Kernel.Proofs.Direct.UserFault
