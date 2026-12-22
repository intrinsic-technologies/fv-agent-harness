import Kernel.Proofs.ProcessRunKillScanTable
import Kernel.Proofs.ProcessRunKillReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell OutsideTF)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh AtSchedule AnswerWords OutsideCall
  GuardBytes stateCell state_field raxCell rax_nat answer_write Reply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {j : Nat} {s : TraceStates} {i : Fin 16} {ip : Addr} {x u z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem table_outside (i : Fin 16) {k : Nat} (hk : k < 16) (off : Nat) (ho : off ≤ 8) :
    Inside (outsideKill i) (scanRow k + BitVec.ofNat 64 (0x20d4c0 + off)) 4 := by
  have sum : (scanRow k + BitVec.ofNat 64 (0x20d4c0 + off)).toNat = 0x20d4c0 + 912 * k + off := by
    simp [scanRow,BitVec.toNat_add] <;> omega
  have tf := procTF_nat i
  have ii := i.isLt
  unfold Inside
  rw [sum]
  refine ⟨by omega,by omega,fun q lo hi => ?_⟩
  unfold outsideKill OutsideCall OutsideTF Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem caller_outside (i : Fin 16) : Inside (outsideKill i) (fieldAddr i 692) 4 := by
  have area := field_workspace i (off := 692) (n := 4) (by omega)
  refine ⟨area.1,area.2.1,?_⟩
  intro q lo hi
  have tf := procTF_nat i
  have ii := i.isLt
  rw [field_nat i (by omega : 692 ≤ 912)] at lo hi
  unfold outsideKill OutsideCall OutsideTF Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem KillRoute.proc (src : KillRoute i x u) : u.regs[7] = entryAddr i := by
  obtain ⟨_,_,_,y,f,keep,_⟩ := src
  exact (keep 7 (by decide) (by decide)).trans f.proc

omit [Kernel.Proofs.NetworkConfig] in
theorem KillRoute.table (src : KillRoute i x u) :
    TableEq x.ram (killStack u.regs u.ram) (entryAddr i) := by
  obtain ⟨_,_,_,y,f,_,mem⟩ := src
  have fr : Frame (fun q => ¬ Window 0x123fee0 56 q) (SysTransition.pushed y)
      (killStack u.regs u.ram) := by
    rw [mem]
    exact killStack_frame _ _
  have outside : Frame (outsideKill i) x.ram (killStack u.regs u.ram) :=
    fun q hq => (fr q hq.2).trans (f.afterPush.frame q hq.1)
  refine ⟨fun k hk => ⟨?_,?_,?_⟩,?_⟩
  · exact (outside.load (n := 32) (table_outside i hk 0 (by omega))).symm
  · exact (outside.load (n := 32) (table_outside i hk 4 (by omega))).symm
  · exact (outside.load (n := 32) (table_outside i hk 8 (by omega))).symm
  · exact (outside.load (n := 32) (caller_outside i)).symm

omit [Kernel.Proofs.NetworkConfig] in
theorem KillRoute.refusedBy (src : KillRoute i x u) {n : Nat} {S : Addr → Prop}
    (check : ∀ y : View, y.pc = 0x201d97 → KillSetup u.regs u.ram y →
      SysTransition.History.Safe.Proof n y (fun z => ∃ r, Failed u.regs u.ram r z ∧ S r)) :
    SysTransition.History.Safe.Proof (11 + (n + 9)) u
      (fun z => ∃ r, KillRefused u.regs u.ram r z ∧ S r) := by
  obtain ⟨target,_,_,y,f,keep,mem⟩ := src
  have sp := (keep 4 (by decide) (by decide)).trans f.spAt
  apply AvoidCert.atPc target
  refine AvoidCert.bind (kill_enter _ _ _ sp) ?_
  rintro w ⟨pc,_,h⟩
  refine AvoidCert.bind (check w pc h) ?_
  rintro t ⟨r,failed,hr⟩
  refine (kill_exit failed ?_).weaken fun v hv => ⟨r,hv,hr⟩
  rw [mem,← f.spAt]
  exact f.toCaller.returnWord

theorem KillRoute.scheduleAny (src : KillRoute i x u) (o : Origin s j i ip x) {r : Addr}
    (h : KillRefused u.regs u.ram r z) (hr : r ≠ KernelObjects.Dispatch.kBlock) :
    SysTransition.History.Safe.Proof 14 z (KillAnswer i x r) := by
  obtain ⟨_,_,_,y,f,keep,mem⟩ := src
  have reply : Reply i z := ⟨h.pc,h.sp,
    h.bx.trans ((keep 3 (by decide) (by decide)).trans f.bx),
    h.stride.trans ((keep 15 (by decide) (by decide)).trans f.stride)⟩
  have fr : Frame (fun q => ¬ Window 0x123fee0 56 q) (SysTransition.pushed y) z.ram := by
    rw [h.mem,mem]
    exact killStack_frame _ _
  have outside : Frame (outsideKill i) x.ram z.ram :=
    fun p hp => (fr p hp.2).trans (f.afterPush.frame p hp.1)
  have role : Frame RoleBytes (s j).cpu.external z.ram :=
    (o.guards.trans (outside.mono fun _ hp => guard_outside_kill hp i)).mono fun _ hp => .inr hp
  have state : memLoad z.ram (stateCell i) 32 = 1 := by
    rw [state_field]
    exact (role.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).trans
      ((field_load (s j) i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec o.runnable))
  have ret : memLoad z.ram 0x123ff48 64 = 0x2070b2 := by
    refine (fr.load (a := 0x123ff48) (n := 64) ?_).trans f.afterPush.ret.read
    unfold Inside Window
    simp only [BitVec.reduceToNat]
    exact ⟨by decide,by decide,fun _ _ _ => by omega⟩
  apply (SysTransition.History.Safe.Reply.nonblocking reply ret state
    (by rw [h.value]; exact hr)).weaken
  rintro v ⟨sched,eq⟩
  rw [h.value] at eq
  refine ⟨sched,?_,?_⟩
  · rw [eq]
    apply answer_write
    intro t ht
    apply (f.afterPush.words t ht).frame fr
    intro q hq
    have tf := procTF_nat i
    have atT : (cell (procTF i) t).toNat = (procTF i).toNat + 8*t := addr_sum _ _ (by omega)
    unfold Window
    rw [addr_sum _ _ (by omega)]
    omega
  · rw [eq]
    have ra := rax_nat i
    refine Frame.afterWrite _ _ _ outside (by omega) ?_
    intro p hp lo hi
    apply hp.1.1
    unfold Window
    rw [procTF_nat]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ScanResult.ready {m : Ram} {pid : BitVec 32} {p sig r : Addr}
    (h : ScanResult m pid p sig r) : r ≠ KernelObjects.Dispatch.kBlock := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,(⟨_,rfl⟩ | ⟨_,_,rfl⟩)⟩ <;> decide

def scanCost (m : Ram) (pid : BitVec 32) (p sig : Addr) : Nat :=
  4 + (loopCost m pid 16 0 + outCost (hitCost m p sig) m pid 16 0)

omit [Kernel.Proofs.NetworkConfig] in
theorem TableEq.scanCost {m m' : Ram} {p : Addr} (T : TableEq m m' p) (pid : BitVec 32)
    (sig : Addr) : scanCost m pid p sig = scanCost m' pid p sig := by
  unfold ProcessKill.scanCost
  rw [T.loop_cost 16 0 (by omega),T.out_cost (fun t ht => T.hit_cost sig ht) 16 0 (by omega)]

theorem kill_answer_scanWith (o : Origin s j i ip x) (nr : regRax (s j).cpu = 26)
    {a : Nat} (start : ∀ {u y : View}, KillRoute i x u → y.pc = 0x201d97 →
      KillSetup u.regs u.ram y → SysTransition.History.Safe.Proof a y (PidReady u.regs u.ram))
    (good : ¬ BadPid x.regs[7])
    (safe : ∀ t, ¬ Victim x.ram (x.regs[7].setWidth 32) (entryAddr i) x.regs[6] t) :
    SysTransition.History.Safe.Proof
      (185 + ((11 + ((a + scanCost x.ram (x.regs[7].setWidth 32) (entryAddr i) x.regs[6]) + 9)) + 14))
      x (fun z => ∃ r, KillAnswer i x r z ∧
        ScanResult x.ram (x.regs[7].setWidth 32) (entryAddr i) x.regs[6] r) := by
  refine AvoidCert.bind (kill_route o nr) fun u h => ?_
  have p7 := h.proc
  have T := h.table
  have pid6 : u.regs[6].setWidth 32 = x.regs[7].setWidth 32 := by rw [h.pid]
  have sig2 : u.regs[2] = x.regs[6] := h.sig
  have cost : scanCost x.ram (x.regs[7].setWidth 32) (entryAddr i) x.regs[6] =
      scanCost (killStack u.regs u.ram) (u.regs[6].setWidth 32) u.regs[7] u.regs[2] := by
    rw [pid6,p7,sig2]
    exact T.scanCost _ _
  rw [cost]
  have good' : ¬ BadPid u.regs[6] := by rw [h.pid]; exact good
  have caller : Inside Direct.Inputs (u.regs[7] + 0x2b4) 4 := by
    rw [p7]
    exact ProcessRun.proc_input i (off := 0x2b4) (n := 4) (by decide)
  have safe' : ∀ t, ¬ Victim (killStack u.regs u.ram) (u.regs[6].setWidth 32) u.regs[7] u.regs[2] t := by
    intro t v
    rw [pid6,p7,sig2] at v
    exact safe t (T.symm.victim v)
  refine AvoidCert.bind (h.refusedBy (S := ScanResult (killStack u.regs u.ram)
    (u.regs[6].setWidth 32) u.regs[7] u.regs[2]) fun y pc hs =>
      AvoidCert.bind (start h pc hs) fun z hz => scanFrom hz good' caller safe') ?_
  rintro z ⟨r,refused,res⟩
  refine (h.scheduleAny o refused res.ready).weaken fun v hv => ⟨r,hv,?_⟩
  rw [pid6,p7,sig2] at res
  exact T.symm.result res

theorem kill_answer_scan9 (o : Origin s j i ip x) (nr : regRax (s j).cpu = 26)
    (nine : x.regs[6] = 9) (good : ¬ BadPid x.regs[7])
    (safe : ∀ t, ¬ Victim x.ram (x.regs[7].setWidth 32) (entryAddr i) x.regs[6] t) :
    SysTransition.History.Safe.Proof
      (185 + ((11 + ((2 + scanCost x.ram (x.regs[7].setWidth 32) (entryAddr i) x.regs[6]) + 9)) + 14))
      x (fun z => ∃ r, KillAnswer i x r z ∧
        ScanResult x.ram (x.regs[7].setWidth 32) (entryAddr i) x.regs[6] r) :=
  kill_answer_scanWith o nr (fun h pc hs => kill_start9 pc hs (h.sig.trans nine)) good safe

theorem kill_answer_scan0 (o : Origin s j i ip x) (nr : regRax (s j).cpu = 26)
    (zero : x.regs[6] = 0) (good : ¬ BadPid x.regs[7]) :
    SysTransition.History.Safe.Proof
      (185 + ((11 + ((5 + scanCost x.ram (x.regs[7].setWidth 32) (entryAddr i) x.regs[6]) + 9)) + 14))
      x (fun z => ∃ r, KillAnswer i x r z ∧
        ScanResult x.ram (x.regs[7].setWidth 32) (entryAddr i) x.regs[6] r) :=
  kill_answer_scanWith o nr (fun h pc hs => kill_start0 pc hs (h.sig.trans zero)) good
    fun _ v => v.2.2.1 zero

end Kernel.Proofs.Direct.SlotModel.ProcessKill
