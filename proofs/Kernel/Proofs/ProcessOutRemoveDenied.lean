import Kernel.Proofs.ProcessOutRemoveBody
import Kernel.Proofs.FamilyPathsDenied

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs cap_zero entryAddr fieldAddr field field_load lm)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.ProcessOutside
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
set_option pp.structureInstances false

variable {i : Fin 16} {rs : Regs} {m : Ram}

theorem refusedCheck (q : Kind) (fl : Addr) (proc : rs[7] = entryAddr i)
    (cap : memLoad m (fieldAddr i 708) 32 = 0) :
    PutJournal.Cert 2 ⟨q.pc 0,rs,fl,m⟩
      (· = ⟨q.pc 54,rs,(cmpSpec (memLoad m (fieldAddr i 708) 32) 0).store fl,m⟩) := by
  have cmp : OtherSite (q.pc 0) (Direct.ProcessRun.cmpDword (.base 7 (.d32 708)) 0) := by
    cases q
    · exact markOther _ _ ip2047c0 rfl unchanged rfl
    · exact markOther _ _ ip204960 rfl unchanged rfl
  have branch : OtherSite (q.pc 7) (Direct.Form.jcc 4 0x2d) := by
    cases q
    · exact markOther _ _ ip2047c7 rfl unchanged rfl
    · exact markOther _ _ ip204967 rfl unchanged rfl
  refine AvoidCert.issue cmp rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  change PutJournal.Cert 1
    ⟨q.pc 0 + 7,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
  rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
  refine AvoidCert.jcc branch (q.pc 54) (q.pc 9) (by cases q <;> decide)
    (by cases q <;> rfl) (by cases q <;> decide) (by cases q <;> rfl) ?_
  apply AvoidCert.done
  simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,ite_eq_left cap]

theorem refusedCert (q : Kind) (fl : Addr) (proc : rs[7] = entryAddr i)
    (sp : rs[4] = 0x123ff18) (ret : memLoad m 0x123ff18 64 = 0x200cae)
    (cap : memLoad m (fieldAddr i 708) 32 = 0) :
    PutJournal.Cert 4 ⟨q.pc 0,rs,fl,m⟩ (PathReturn rs 0xfffffffffffffff3 m) := by
  have check := refusedCheck q fl proc cap
  rw [cap] at check
  refine AvoidCert.bind check (k := 2) ?_
  rintro _ rfl
  cases q
  case rmdir =>
    change PutJournal.Cert 2 ⟨0x2047f6,rs,(cmpSpec 0#32 0).store fl,m⟩ _
    slot_avoid_step (markOther _ _ ip2047f6 rfl unchanged rfl) with [sp]
    refine AvoidCert.retTo (markOther _ _ ip2047fd rfl unchanged rfl) 0x200cae (by decide) rfl ?_ ?_ ?_
    all_goals try direct_normalize
    · slot_guard [sp]
    · simpa [sp] using ret
    apply AvoidCert.done
    simp only [sp]
    exact ⟨rfl,by simp,by simp,by simp,by simp,rfl⟩
  case unlink =>
    change PutJournal.Cert 2 ⟨0x204996,rs,(cmpSpec 0#32 0).store fl,m⟩ _
    slot_avoid_step (markOther _ _ ip204996 rfl unchanged rfl) with [sp]
    refine AvoidCert.retTo (markOther _ _ ip20499d rfl unchanged rfl) 0x200cae (by decide) rfl ?_ ?_ ?_
    all_goals try direct_normalize
    · slot_guard [sp]
    · simpa [sp] using ret
    apply AvoidCert.done
    simp only [sp]
    exact ⟨rfl,by simp,by simp,by simp,by simp,rfl⟩

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {ip : Addr} {x y : View}

variable [Kernel.Proofs.NetworkConfig]

theorem runOutside (resolve : ResolvePrefix) (q : Kind)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y q.number 0x200cae x)
    (mt : Matches x (view h)) (rd : SlotModel.Ready w e h) (kc : KernelState h)
    (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig OutsideStep cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) := by
  by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
  case neg =>
    have allowed := FamilyFiles.allowedEntry src ent fresh hd mt cap
    obtain ⟨cost,pos,plan⟩ := bodyOutside resolve q src call pre ent hist fresh hd mt allowed rd kc hm
    exact ⟨cost,pos,plan.weaken fun post => ⟨post.1,post.2.1⟩⟩
  have pc : (view h).pc = q.pc 0 := mt.pc.trans (hd.pc.trans (by cases q <;> rfl))
  have proc : (view h).regs[7] = entryAddr i := by
    rw [mt.regs]
    exact (hd.keep 7 (by decide) (by decide)).trans fresh.proc
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have word := hd.word
  rw [sp] at word
  have ret : memLoad (view h).ram 0x123ff18 64 = 0x200cae :=
    (mt.mem.load (by direct_bounds)).trans word
  have zero : memLoad (view h).ram (fieldAddr i 708) 32 = 0 := by
    have inp := SlotModel.ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
    rw [mt.mem.load (n := 32) inp,hd.mem,
      fresh.afterPush.frame.load (n := 32)
        (SlotModel.ProcessRun.call_outside_field i (off := 708) (by decide) (by decide))]
    exact (ent.frame.load inp).trans ((field_load _ i (off := 708) (by decide)).trans
      (congrArg UInt32.toBitVec cap))
  have cert := refusedCert q (view h).flags proc (by rw [mt.regs]; exact sp) ret zero
  have handler : KernelHandler w e sig := kernelHandler call.env
  have plan := walkRead (k := l) b handler rd kc hm (.refl _)
    (AvoidCert.atPc pc cert)
  refine ⟨4,by decide,plan.weaken ?_⟩
  rintro _ c ⟨_,seg,_,z,post,rel⟩
  have result := (post.result (by decide) (PathEffect.inputs (Frame.refl _))).actual rel
  exact ⟨result.endAt seg,result.value⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
