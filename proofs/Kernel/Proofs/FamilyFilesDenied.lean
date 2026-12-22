import Kernel.Proofs.WordCompareOpenSites
import Kernel.Proofs.SlotModelHistoryGetpid

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem ip204250 : Site 0x204250 (Direct.ProcessRun.cmpDword (.base 7 (.d32 708)) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip204257 : Site 0x204257 (Form.jcc 4 0x79) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2042d2 : Site 0x2042d2 (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2042d9 : Site 0x2042d9 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip204310 : Site 0x204310 (Direct.ProcessRun.cmpDword (.base 7 (.d32 708)) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip204317 : Site 0x204317 (Form.jcc 4 0x37) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204350 : Site 0x204350 (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204357 : Site 0x204357 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip2043b0 : Site 0x2043b0 (Direct.ProcessRun.cmpDword (.base 7 (.d32 708)) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2043b7 : Site 0x2043b7 (Form.jcc32 4 0x1d8) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204595 : Site 0x204595 (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20459c : Site 0x20459c (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

open X86 X86.Helpers X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

slot_history Safe.routeOpen
slot_history Safe.routeStat
slot_history Safe.routeLstat
slot_history Safe.routeChmod
slot_history Safe.routeGetdents64
slot_history Safe.tail208354
slot_history Safe.tail20843e
slot_history Safe.tail20831a
slot_history Safe.tail2083d2

abbrev Proof := SysTransition.History.Safe.Proof

theorem openCheck (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) :
    Proof 2 ⟨0x203c70,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 708) 32) 0x203d4d 0x203c7d) := by
  refine AvoidCert.issue (stamp _ _ FsRun.Open.ip203c70 rfl sameMx) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside _ (rs[7] + 708) 4
    rw [proc]
    exact ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  · change Proof 1 ⟨0x203c77,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc32 (stamp _ _ FsRun.Open.ip203c77 rfl sameMx)
      0x203d4d 0x203c7d (by decide +kernel) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

theorem statCheck (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) :
    Proof 2 ⟨0x204250,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 708) 32) 0x2042d2 0x204259) := by
  refine AvoidCert.issue (stamp _ _ ip204250 rfl sameMx) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside _ (rs[7] + 708) 4
    rw [proc]
    exact ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  · change Proof 1 ⟨0x204257,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc (stamp _ _ ip204257 rfl sameMx)
      0x2042d2 0x204259 (by decide +kernel) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

theorem chmodCheck (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) :
    Proof 2 ⟨0x204310,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 708) 32) 0x204350 0x204319) := by
  refine AvoidCert.issue (stamp _ _ ip204310 rfl sameMx) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside _ (rs[7] + 708) 4
    rw [proc]
    exact ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  · change Proof 1 ⟨0x204317,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc (stamp _ _ ip204317 rfl sameMx)
      0x204350 0x204319 (by decide +kernel) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

theorem getdentsCheck (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) :
    Proof 2 ⟨0x2043b0,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 708) 32) 0x204595 0x2043bd) := by
  refine AvoidCert.issue (stamp _ _ ip2043b0 rfl sameMx) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside _ (rs[7] + 708) 4
    rw [proc]
    exact ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  · change Proof 1 ⟨0x2043b7,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc32 (stamp _ _ ip2043b7 rfl sameMx)
      0x204595 0x2043bd (by decide +kernel) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

theorem openTail (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123ff18) (word : memLoad m 0x123ff18 64 = 0x200cae) :
    Proof 2 ⟨0x203d4d,rs,fl,m⟩ (Denied rs m 0xfffffffffffffff3) := by
  slot_avoid_step (stamp _ _ FsRun.Open.ip203d4d rfl sameMx) with [sp]
  refine AvoidCert.retTo (stamp _ _ FsRun.Open.ip203d54 rfl sameMx)
    0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp] using word
  apply AvoidCert.done
  simp only [sp]
  refine ⟨rfl,by simp,?_,?_,rfl⟩
  · simp
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

theorem statTail (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123ff18) (word : memLoad m 0x123ff18 64 = 0x200cae) :
    Proof 2 ⟨0x2042d2,rs,fl,m⟩ (Denied rs m 0xfffffffffffffff3) := by
  slot_avoid_step (stamp _ _ ip2042d2 rfl sameMx) with [sp]
  refine AvoidCert.retTo (stamp _ _ ip2042d9 rfl sameMx)
    0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp] using word
  apply AvoidCert.done
  simp only [sp]
  refine ⟨rfl,by simp,?_,?_,rfl⟩
  · simp
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

theorem chmodTail (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123ff18) (word : memLoad m 0x123ff18 64 = 0x200cae) :
    Proof 2 ⟨0x204350,rs,fl,m⟩ (Denied rs m 0xfffffffffffffff3) := by
  slot_avoid_step (stamp _ _ ip204350 rfl sameMx) with [sp]
  refine AvoidCert.retTo (stamp _ _ ip204357 rfl sameMx)
    0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp] using word
  apply AvoidCert.done
  simp only [sp]
  refine ⟨rfl,by simp,?_,?_,rfl⟩
  · simp
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

theorem getdentsTail (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123ff18) (word : memLoad m 0x123ff18 64 = 0x200cae) :
    Proof 2 ⟨0x204595,rs,fl,m⟩ (Denied rs m 0xfffffffffffffff3) := by
  slot_avoid_step (stamp _ _ ip204595 rfl sameMx) with [sp]
  refine AvoidCert.retTo (stamp _ _ ip20459c rfl sameMx)
    0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp] using word
  apply AvoidCert.done
  simp only [sp]
  refine ⟨rfl,by simp,?_,?_,rfl⟩
  · simp
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

def Refuses (dst : Addr) (i : Fin 16) : Prop :=
  ∀ (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram), rs[7] = entryAddr i →
    rs[4] = 0x123ff18 → memLoad m 0x123ff18 64 = 0x200cae →
    memLoad m (fieldAddr i 708) 32 = 0 →
    Proof 4 ⟨dst,rs,fl,m⟩ (Denied rs m 0xfffffffffffffff3)

variable {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}

variable [Kernel.Proofs.NetworkConfig]

theorem deniedAnswer {r land dst : Addr} {cost : Nat}
    (o : Origin s j i ip x) (nr : regRax (s j).cpu = r) (valid : r.toNat < 36)
    (route : SysTransition.History.Safe.Route 0x2082af land r cost)
    (tail : SysTransition.History.Safe.TailCall land dst)
    (body : Refuses dst i) (cap : field (s j) i lm.procFsCapOff = 0) :
    Proof (162 + ((9 + cost) + (2 + (4 + 14)))) x
      (SysTransition.Answer i x 0xfffffffffffffff3) := by
  apply AvoidCert.bind (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num : number y = r := (f.user _ o.regs).1.trans nr
  have route' : SysTransition.History.Safe.Route 0x2082af land (number y) cost := by
    rw [num]
    exact route
  apply AvoidCert.bind
    (SysTransition.History.Safe.select f.toCaller (by rw [num]; omega) route')
  intro z h
  apply AvoidCert.bind (tail h.pc (h.toArgs.toHeld.stack f.toCaller))
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp : u.regs[4] = 0x123ff18 := (keep 4 (by decide) (by decide)).trans f.spAt
  have ram : u.ram = SysTransition.pushed y := mem.trans h.mem
  have word : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [ram,← f.spAt]
    exact f.toCaller.returnWord
  have capWord : memLoad u.ram (fieldAddr i 708) 32 = 0 := by
    have fr := (o.guards.trans f.afterPush.guards).mono (Q := RoleBytes) fun _ hp => .inr hp
    rw [ram]
    exact (fr.load (n := 32) (role_inside i (off := 708) (by decide) (by decide))).trans
      ((field_load (s j) i (off := 708) (by decide)).trans (congrArg UInt32.toBitVec cap))
  apply AvoidCert.bind (AvoidCert.atPc pc
    (body u.regs u.flags u.ram ((keep 7 (by decide) (by decide)).trans f.proc) sp word capWord))
  intro v d
  have same : KeepsRegs [0,1,2,4,6,8,9] y.regs v.regs := by
    intro t ht ok
    simp at ok
    exact (d.keep t ht (by simp; omega)).trans (keep t ht (by simp; omega))
  have rej : SysTransition.Rejected y 0x200cae 0xfffffffffffffff3 v := by
    refine ⟨d.pc,d.value,?_,same 5 (by decide) (by decide),same 7 (by decide) (by decide),same,
      d.memory.trans ram⟩
    rw [d.sp,f.spAt]
    rfl
  exact SysTransition.History.Safe.Rejected.answer rej f o (by decide)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
