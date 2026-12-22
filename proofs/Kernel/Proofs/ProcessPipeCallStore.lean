import Kernel.Proofs.ProcessPipeCallPause
import Kernel.Proofs.HighCertTrapSecure
import Kernel.Proofs.SysTransitionReadPublic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessRings (Cells Advance Lower)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
  {t n : Nat} {a c : PlatformState} {o : StepObs} {m : Ram}
  {x : View} {pc : Addr} {op : Form} {p : ProcessView.Rings.Pipe}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem storeWitness (h : SlotModel.HighCert.TrapWitness D J w e sig t a c o x pc op) :
    let y := (op.eval x (reading e sig op t a)).apply x
    c.cpu.RIP = y.pc ∧ c.cpu.GPR = y.regs ∧ c.cpu.Event_Blocked.NMI_BLOCKED = false ∧
      Frame FsRun.Records x.ram a.cpu.external ∧ Frame FsRun.Records y.ram c.cpu.external := by
  obtain ⟨u,issued,svc⟩ := h.bus
  have pre : Frame FsRun.Records x.ram a.cpu.external :=
    h.same.mem.mono fun _ hp => Direct.HighCert.Support.inputs D (FsRun.Records.input hp)
  have stable : Frame FsRun.Records u.external.ram c.cpu.external :=
    svc.frame.mono (fun _ hp => (Direct.Inputs.stable h.ready.world (FsRun.Records.input hp)).2)
  have eq := issued.ram
  rw [(raised_fields (sig t) a).2.2.2.2.1] at eq
  rw [eq] at stable
  exact ⟨Eq.trans (congrArg (·.RIP) svc.cpu) issued.raw.pc,
    Eq.trans (congrArg (·.GPR) svc.cpu) issued.raw.regs,
    (issued.ready (h.ready.raise (sig t)) svc).free,pre,
    (Direct.HighCert.writeBoth pre _).trans stable⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem cellsKept {d : Addr} {v : BitVec 32}
    (pre : Frame FsRun.Records m (s t).cpu.external)
    (post : Frame FsRun.Records (memStore m d v) (s (t+1)).cpu.external)
    (bound : d.toNat + 4 ≤ (Pipe.dataAddr (row p)).toNat) :
    Cells s t p := by
  intro i hi
  have eq : ((0 : BitVec 32).toNat + i) % 4096 = i := by
    change (0 + i) % 4096 = i
    rw [Nat.zero_add,Nat.mod_eq_of_lt hi]
  let r := Pipe.ring (row p) 0 i
  have hr : FsRun.Records r := by
    unfold FsRun.Records r
    rw [Pipe.ring_nat,Pipe.data_nat]
    omega
  have alone : Frame (fun q => q = r) m (memStore m d v) := by
    have start := Pipe.data_nat (row p)
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    rintro _ rfl lo lt
    unfold r at lt
    rw [Pipe.ring_nat] at lt
    omega
  rw [← eq,cellEq,cellEq,ProcessRings.readByte_frame post hr,ProcessRings.readByte_frame pre hr]
  exact ProcessRings.readByte_frame alone rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem advanceOfStore (pre : Frame FsRun.Records m (s t).cpu.external)
    (post : Frame FsRun.Records
      (memStore m (Pipe.headAddr (row p)) (Pipe.newHead (row p) n m)) (s (t+1)).cpu.external)
    (pos : 0 < n) (le : n ≤ (Pipe.count m (row p)).toNat) (cap : n ≤ 4096) :
    Advance s t p n := by
  refine ⟨?_,?_,cellsKept pre post (by rw [Pipe.head_nat,Pipe.data_nat]; omega),pos,?_,cap⟩
  · rw [countEq,countEq,countKeep post,countKeep pre]
    unfold Pipe.count
    rw [read_past _ _ _ _ _ (Pipe.headerSep (row p))]
  · unfold ProcessRings.head
    rw [headEq,headEq,headKeep post,headKeep pre]
    have mask := congrArg BitVec.toNat (Pipe.mask (Pipe.head m (row p)) n)
    rw [BitVec.toNat_setWidth,bump,addr_nat (by omega)] at mask
    change (Pipe.newHead (row p) n m).toNat % 2^64 = _ at mask
    rw [Nat.mod_eq_of_lt (by have := (Pipe.newHead (row p) n m).isLt; omega)] at mask
    unfold Pipe.head
    rw [read_back _ _ _ (by decide) (by decide)]
    exact mask
  · rw [countEq,countKeep pre]
    exact le

omit [Kernel.Proofs.NetworkConfig] in
theorem lowerOfStore (pre : Frame FsRun.Records m (s t).cpu.external)
    (post : Frame FsRun.Records (memStore m (Pipe.countAddr (row p))
      (Pipe.count m (row p) - BitVec.ofNat 32 n)) (s (t+1)).cpu.external)
    (le : n ≤ (Pipe.count m (row p)).toNat) : Lower s t p n := by
  refine ⟨?_,cellsKept pre post (by rw [Pipe.count_nat,Pipe.data_nat]; omega),?_⟩
  · unfold ProcessRings.head
    rw [headEq,headEq,headKeep post,headKeep pre]
    unfold Pipe.head
    rw [read_past _ _ _ _ _ (by unfold Separate; rw [Pipe.count_nat,Pipe.head_nat]; omega)]
  · rw [countEq,countEq,countKeep post,countKeep pre]
    have lt := (Pipe.count m (row p)).isLt
    have num : (BitVec.ofNat 32 n).toNat = n := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    unfold Pipe.count
    rw [read_back _ _ _ (by decide) (by decide),
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [num]; exact le)),num]

abbrev headOp := SlotModel.Form.store32X 0x41 0 (.sib 12 none 0 (.d8 0xfc))
abbrev countOp := subMem32 0x41 3 (.sib 12 none 0 .none)

theorem headRetired (h : SlotModel.HighCert.TrapWitness D J w e sig t (s t) (s (t+1)) o
      x 0x20265b headOp)
    (count : x.regs[12] = Pipe.countAddr (row p))
    (value : x.regs[0].setWidth 32 = Pipe.newHead (row p) n x.ram)
    (pos : 0 < n) (le : n ≤ (Pipe.count x.ram (row p)).toNat) (cap : n ≤ 4096) :
    (s t).cpu.CPL = 0 ∧ (s t).cpu.RIP = 0x20265b ∧
    (s t).cpu.GPR[12].toNat = (ProcessView.Rings.base p + 16).toNat ∧
    (s (t+1)).cpu.RIP = 0x202660 ∧ (s (t+1)).cpu.Event_Blocked.NMI_BLOCKED = false ∧
    Advance s t p n := by
  obtain ⟨rip,_,free,pre,post⟩ := storeWitness h
  refine ⟨h.ready.core.priv,h.same.pc.trans h.ip,?_,rip.trans ?_,free,
    advanceOfStore pre ?_ pos le cap⟩
  · have regs : (s t).cpu.GPR = x.regs := h.same.regs
    rw [regs,count,baseEq]
    rfl
  · change x.pc + 5 = _
    rw [h.ip]
    rfl
  · have eval : ((headOp.eval x (reading e sig headOp t (s t))).apply x).ram =
        memStore x.ram (Pipe.headAddr (row p)) (Pipe.newHead (row p) n x.ram) := by
      tame_regs [headOp,count,Pipe.head_back,value]
    rw [eval] at post
    exact post

theorem countRetired (h : SlotModel.HighCert.TrapWitness D J w e sig t (s t) (s (t+1)) o
      x 0x202660 countOp)
    (count : x.regs[12] = Pipe.countAddr (row p))
    (len : x.regs[3] = bump n)
    (le : n ≤ (Pipe.count x.ram (row p)).toNat) :
    (s t).cpu.CPL = 0 ∧ (s t).cpu.RIP = 0x202660 ∧
    (s t).cpu.GPR[12].toNat = (ProcessView.Rings.base p + 16).toNat ∧
    (s (t+1)).cpu.RIP = 0x202664 ∧ Lower s t p n := by
  obtain ⟨rip,_,_,pre,post⟩ := storeWitness h
  refine ⟨h.ready.core.priv,h.same.pc.trans h.ip,?_,rip.trans ?_,
    lowerOfStore pre ?_ le⟩
  · have regs : (s t).cpu.GPR = x.regs := h.same.regs
    rw [regs,count,baseEq]
    rfl
  · change x.pc + 4 = _
    rw [h.ip]
    rfl
  · have eval : ((countOp.eval x (reading e sig countOp t (s t))).apply x).ram =
        memStore x.ram (Pipe.countAddr (row p)) (Pipe.count x.ram (row p) - BitVec.ofNat 32 n) := by
      tame_regs [countOp,subMem32,count,len,Pipe.narrow,Pipe.count]
      all_goals rfl
    rw [eval] at post
    exact post

end Kernel.Proofs.Direct.ProcessPipeCall
