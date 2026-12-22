import Kernel.Proofs.SysTransitionPidCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

omit [Kernel.Proofs.NetworkConfig] in
theorem ip2045f0 : Site 0x2045f0 (Direct.ProcessRun.cmpDword (.base 7 (.d32 708)) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip2045f7 : Site 0x2045f7 (Form.jcc 4 0x43) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20463c : Site 0x20463c (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip204643 : Site 0x204643 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip2047c0 : Site 0x2047c0 (Direct.ProcessRun.cmpDword (.base 7 (.d32 708)) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip2047c7 : Site 0x2047c7 (Form.jcc 4 0x2d) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip2047f6 : Site 0x2047f6 (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip2047fd : Site 0x2047fd (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip204960 : Site 0x204960 (Direct.ProcessRun.cmpDword (.base 7 (.d32 708)) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip204967 : Site 0x204967 (Form.jcc 4 0x2d) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip204996 : Site 0x204996 (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20499d : Site 0x20499d (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip204ab0 : Site 0x204ab0 (Direct.ProcessRun.cmpDword (.base 7 (.d32 708)) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip204ab7 : Site 0x204ab7 (Form.jcc 4 0x62) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip204b1b : Site 0x204b1b (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip204b22 : Site 0x204b22 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_history Safe.routeMkdir
slot_history Safe.routeRmdir
slot_history Safe.routeUnlink
slot_history Safe.routeRename
slot_history Safe.tail208482
slot_history Safe.tail208388
slot_history Safe.tail20846a
slot_history Safe.tail20842c

end Kernel.Proofs.Direct.SlotModel.SysTransition.History

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs Denied tested cap_zero field field_load role_inside lm
  entryAddr fieldAddr)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number Answer AtDispatchEntry
  IssuedCall PidStep Queued Rejected)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

abbrev Proof := SysTransition.History.Safe.Proof

def eacces : Addr := -13

def PathNumber (n : Addr) : Prop := n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15

def deniedCost (n : Addr) : Nat := if n = 15 then 203 else 201

variable {j : Nat} {s : TraceStates} {i : Fin 16} {ip : Addr} {x u : View}

structure PathRoute (i : Fin 16) (dst : Addr) (x u : View) : Prop where
  target : u.pc = dst
  fresh : ∃ y, Fresh i x y ∧ KeepsRegs [0,1,2,6,8,9] y.regs u.regs ∧
    u.ram = SysTransition.pushed y

theorem pathRoute {dst tail : Addr} {cost : Nat} (o : Origin s j i ip x) {n : Addr}
    (nr : regRax (s j).cpu = n) (valid : n.toNat < 36)
    (route : SysTransition.History.Safe.Route 0x2082af tail n cost)
    (jump : SysTransition.History.Safe.TailCall tail dst) :
    Proof (162+((9+cost)+2)) x (PathRoute i dst x) := by
  apply AvoidCert.bind (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have path : SysTransition.History.Safe.Route 0x2082af tail (number y) cost := num.symm ▸ route
  apply AvoidCert.bind (SysTransition.History.Safe.select f.toCaller (by rw [num]; omega) path)
  intro z h
  apply (jump h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro v ⟨pc,regs,mem,_⟩
  exact ⟨pc,y,f,regs ▸ h.toArgs.restored,mem.trans h.mem⟩

theorem mkdirRoute (o : Origin s j i ip x) (nr : regRax (s j).cpu = 12) :
    Proof 183 x (PathRoute i 0x2045f0 x) :=
  pathRoute o nr (by decide) SysTransition.History.Safe.routeMkdir
    SysTransition.History.Safe.tail208482

theorem rmdirRoute (o : Origin s j i ip x) (nr : regRax (s j).cpu = 13) :
    Proof 183 x (PathRoute i 0x2047c0 x) :=
  pathRoute o nr (by decide) SysTransition.History.Safe.routeRmdir
    SysTransition.History.Safe.tail208388

theorem unlinkRoute (o : Origin s j i ip x) (nr : regRax (s j).cpu = 14) :
    Proof 183 x (PathRoute i 0x204960 x) :=
  pathRoute o nr (by decide) SysTransition.History.Safe.routeUnlink
    SysTransition.History.Safe.tail20846a

theorem renameRoute (o : Origin s j i ip x) (nr : regRax (s j).cpu = 15) :
    Proof 185 x (PathRoute i 0x204ab0 x) :=
  pathRoute o nr (by decide) SysTransition.History.Safe.routeRename
    SysTransition.History.Safe.tail20842c

omit [Kernel.Proofs.NetworkConfig] in
theorem mkdirCheck (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16) (proc : rs[7] = entryAddr i) :
    Proof 2 ⟨0x2045f0,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 708) 32) 0x20463c 0x2045f9) := by
  refine AvoidCert.issue (stamp _ _ ip2045f0 rfl sameMx) rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  · change Proof 1 ⟨0x2045f7,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc (stamp _ _ ip2045f7 rfl sameMx)
      0x20463c 0x2045f9 (by decide) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

omit [Kernel.Proofs.NetworkConfig] in
theorem rmdirCheck (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16) (proc : rs[7] = entryAddr i) :
    Proof 2 ⟨0x2047c0,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 708) 32) 0x2047f6 0x2047c9) := by
  refine AvoidCert.issue (stamp _ _ ip2047c0 rfl sameMx) rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  · change Proof 1 ⟨0x2047c7,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc (stamp _ _ ip2047c7 rfl sameMx)
      0x2047f6 0x2047c9 (by decide) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

omit [Kernel.Proofs.NetworkConfig] in
theorem unlinkCheck (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16) (proc : rs[7] = entryAddr i) :
    Proof 2 ⟨0x204960,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 708) 32) 0x204996 0x204969) := by
  refine AvoidCert.issue (stamp _ _ ip204960 rfl sameMx) rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  · change Proof 1 ⟨0x204967,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc (stamp _ _ ip204967 rfl sameMx)
      0x204996 0x204969 (by decide) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

omit [Kernel.Proofs.NetworkConfig] in
theorem renameCheck (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16) (proc : rs[7] = entryAddr i) :
    Proof 2 ⟨0x204ab0,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 708) 32) 0x204b1b 0x204ab9) := by
  refine AvoidCert.issue (stamp _ _ ip204ab0 rfl sameMx) rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  · change Proof 1 ⟨0x204ab7,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc (stamp _ _ ip204ab7 rfl sameMx)
      0x204b1b 0x204ab9 (by decide) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

omit [Kernel.Proofs.NetworkConfig] in
theorem mkdirRefused (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) (cap : memLoad m (fieldAddr i 708) 32 = 0) :
    Proof 4 ⟨0x2045f0,rs,fl,m⟩ (Denied rs m eacces) := by
  have check := mkdirCheck rs fl m i proc
  rw [cap] at check
  refine check.bind (k := 2) ?_
  rintro _ rfl
  change Proof 2 ⟨0x20463c,rs,(cmpSpec 0#32 0).store fl,m⟩ _
  slot_avoid_step (stamp _ _ ip20463c rfl sameMx) with [sp]
  refine AvoidCert.retTo (stamp _ _ ip204643 rfl sameMx) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp] using ret
  apply AvoidCert.done
  simp only [sp]
  refine ⟨rfl,by simp,?_,?_,rfl⟩
  · simp [eacces]
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

omit [Kernel.Proofs.NetworkConfig] in
theorem rmdirRefused (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) (cap : memLoad m (fieldAddr i 708) 32 = 0) :
    Proof 4 ⟨0x2047c0,rs,fl,m⟩ (Denied rs m eacces) := by
  have check := rmdirCheck rs fl m i proc
  rw [cap] at check
  refine check.bind (k := 2) ?_
  rintro _ rfl
  change Proof 2 ⟨0x2047f6,rs,(cmpSpec 0#32 0).store fl,m⟩ _
  slot_avoid_step (stamp _ _ ip2047f6 rfl sameMx) with [sp]
  refine AvoidCert.retTo (stamp _ _ ip2047fd rfl sameMx) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp] using ret
  apply AvoidCert.done
  simp only [sp]
  refine ⟨rfl,by simp,?_,?_,rfl⟩
  · simp [eacces]
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

omit [Kernel.Proofs.NetworkConfig] in
theorem unlinkRefused (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) (cap : memLoad m (fieldAddr i 708) 32 = 0) :
    Proof 4 ⟨0x204960,rs,fl,m⟩ (Denied rs m eacces) := by
  have check := unlinkCheck rs fl m i proc
  rw [cap] at check
  refine check.bind (k := 2) ?_
  rintro _ rfl
  change Proof 2 ⟨0x204996,rs,(cmpSpec 0#32 0).store fl,m⟩ _
  slot_avoid_step (stamp _ _ ip204996 rfl sameMx) with [sp]
  refine AvoidCert.retTo (stamp _ _ ip20499d rfl sameMx) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp] using ret
  apply AvoidCert.done
  simp only [sp]
  refine ⟨rfl,by simp,?_,?_,rfl⟩
  · simp [eacces]
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

omit [Kernel.Proofs.NetworkConfig] in
theorem renameRefused (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) (cap : memLoad m (fieldAddr i 708) 32 = 0) :
    Proof 4 ⟨0x204ab0,rs,fl,m⟩ (Denied rs m eacces) := by
  have check := renameCheck rs fl m i proc
  rw [cap] at check
  refine check.bind (k := 2) ?_
  rintro _ rfl
  change Proof 2 ⟨0x204b1b,rs,(cmpSpec 0#32 0).store fl,m⟩ _
  slot_avoid_step (stamp _ _ ip204b1b rfl sameMx) with [sp]
  refine AvoidCert.retTo (stamp _ _ ip204b22 rfl sameMx) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp] using ret
  apply AvoidCert.done
  simp only [sp]
  refine ⟨rfl,by simp,?_,?_,rfl⟩
  · simp [eacces]
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

theorem capWord {y : View} (o : Origin s j i ip x) (f : Fresh i x y) :
    memLoad (SysTransition.pushed y) (fieldAddr i 708) 32 =
      (field (s j) i lm.procFsCapOff).toBitVec := by
  have role : Frame Direct.ProcessRun.RoleBytes (s j).cpu.external (SysTransition.pushed y) :=
    (o.guards.trans f.afterPush.guards).mono (Q := Direct.ProcessRun.RoleBytes) fun _ hp => .inr hp
  exact (role.load (n := 32) (role_inside i (off := 708) (by decide) (by decide))).trans
    (field_load (s j) i (off := 708) (by decide))

theorem refusedAnswer {dst : Addr} (o : Origin s j i ip x) (r : PathRoute i dst x u)
    (body : ∀ (rs : Regs) (fl : Addr) (m : Ram), rs[7] = entryAddr i → rs[4] = 0x123ff18 →
      memLoad m 0x123ff18 64 = 0x200cae → memLoad m (fieldAddr i 708) 32 = 0 →
      Proof 4 ⟨dst,rs,fl,m⟩ (Denied rs m eacces))
    (cap : field (s j) i lm.procFsCapOff = 0) :
    Proof 18 u (Answer i x eacces) := by
  obtain ⟨target,y,f,keep,mem⟩ := r
  have sp : u.regs[4] = 0x123ff18 := (keep 4 (by decide) (by decide)).trans f.spAt
  have proc : u.regs[7] = entryAddr i := (keep 7 (by decide) (by decide)).trans f.proc
  have ret : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [mem,← f.spAt]
    exact f.toCaller.returnWord
  have zero : memLoad u.ram (fieldAddr i 708) 32 = 0 := by
    rw [mem,capWord o f,cap]
    all_goals rfl
  apply AvoidCert.atPc target
  apply AvoidCert.bind (k := 14) (body u.regs u.flags u.ram proc sp ret zero)
  intro v d
  have rej : Rejected y 0x200cae eacces v := by
    refine ⟨d.pc,d.value,?_,?_,?_,?_,d.memory.trans mem⟩
    · rw [d.sp,f.spAt]
      all_goals decide
    · exact (d.keep 5 (by decide) (by decide)).trans (keep 5 (by decide) (by decide))
    · exact (d.keep 7 (by decide) (by decide)).trans (keep 7 (by decide) (by decide))
    · intro t ht ok
      simp at ok
      exact (d.keep t ht (by simp; omega)).trans (keep t ht (by simp; omega))
  exact SysTransition.History.Safe.Rejected.answer rej f o (by decide)

theorem mkdirDenied (o : Origin s j i ip x) (nr : regRax (s j).cpu = 12)
    (cap : field (s j) i lm.procFsCapOff = 0) : Proof 201 x (Answer i x eacces) :=
  (mkdirRoute o nr).bind (k := 18) fun _ r => refusedAnswer o r (fun rs fl m => mkdirRefused rs fl m i) cap

theorem rmdirDenied (o : Origin s j i ip x) (nr : regRax (s j).cpu = 13)
    (cap : field (s j) i lm.procFsCapOff = 0) : Proof 201 x (Answer i x eacces) :=
  (rmdirRoute o nr).bind (k := 18) fun _ r => refusedAnswer o r (fun rs fl m => rmdirRefused rs fl m i) cap

theorem unlinkDenied (o : Origin s j i ip x) (nr : regRax (s j).cpu = 14)
    (cap : field (s j) i lm.procFsCapOff = 0) : Proof 201 x (Answer i x eacces) :=
  (unlinkRoute o nr).bind (k := 18) fun _ r => refusedAnswer o r (fun rs fl m => unlinkRefused rs fl m i) cap

theorem renameDenied (o : Origin s j i ip x) (nr : regRax (s j).cpu = 15)
    (cap : field (s j) i lm.procFsCapOff = 0) : Proof 203 x (Answer i x eacces) :=
  (renameRoute o nr).bind (k := 18) fun _ r => refusedAnswer o r (fun rs fl m => renameRefused rs fl m i) cap

theorem deniedAnswer (o : Origin s j i ip x) (nr : PathNumber (regRax (s j).cpu))
    (cap : field (s j) i lm.procFsCapOff = 0) :
    Proof (deniedCost (regRax (s j).cpu)) x (Answer i x eacces) := by
  have c12 : (12 : Addr) ≠ 15 := by decide
  have c13 : (13 : Addr) ≠ 15 := by decide
  have c14 : (14 : Addr) ≠ 15 := by decide
  rcases nr with h|h|h|h <;> rw [deniedCost,h]
  · rw [ite_eq_right c12]; exact mkdirDenied o h cap
  · rw [ite_eq_right c13]; exact rmdirDenied o h cap
  · rw [ite_eq_right c14]; exact unlinkDenied o h cap
  · rw [ite_eq_left rfl]; exact renameDenied o h cap

omit [Kernel.Proofs.NetworkConfig] in
theorem deniedCost_pos (n : Addr) : 0 < deniedCost n := by
  unfold deniedCost
  split <;> decide

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k n : Nat}

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
