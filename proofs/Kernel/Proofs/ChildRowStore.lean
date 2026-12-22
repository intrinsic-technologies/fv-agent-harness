import Kernel.Proofs.ChildRowFrame
import Kernel.Proofs.ProcessPipeCallWriteStore
import Kernel.Proofs.ProcessPipeCallConsume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (storeWitness headOp countOp singleStore headKeep
  countKeep loopHeader tailAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
  {t n i : Nat} {o : StepObs} {m r : Ram} {v : BitVec 8}
  {x : View} {p : Fin 16} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
private theorem cellsKept {d : Addr} {z : BitVec 32}
    (pre : Frame FsRun.Records m (s t).cpu.external)
    (post : Frame FsRun.Records (memStore m d z) (s (t+1)).cpu.external)
    (bound : d.toNat + 4 ≤ (Pipe.dataAddr p).toNat) :
    Cells s p t := by
  have start := Pipe.data_nat p
  have fr := singleStore pre post (by omega)
  exact fun _ hi => cellOutside fr hi (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem advanceOfStore (pre : Frame FsRun.Records m (s t).cpu.external)
    (post : Frame FsRun.Records
      (memStore m (Pipe.headAddr p) (Pipe.newHead p n m)) (s (t+1)).cpu.external)
    (pos : 0 < n) (le : n ≤ (Pipe.count m p).toNat) (cap : n ≤ 4096) :
    Advance s p t n := by
  refine ⟨?_,?_,cellsKept pre post (by rw [Pipe.head_nat,Pipe.data_nat]; omega),pos,?_,cap⟩
  · rw [countEq,countEq,countKeep post,countKeep pre]
    unfold Pipe.count
    rw [read_past _ _ _ _ _ (Pipe.headerSep p)]
  · rw [headEq,headEq,headKeep post,headKeep pre]
    have mask := congrArg BitVec.toNat (Pipe.mask (Pipe.head m p) n)
    rw [BitVec.toNat_setWidth,bump,addr_nat (by omega)] at mask
    change (Pipe.newHead p n m).toNat % 2^64 = _ at mask
    rw [Nat.mod_eq_of_lt (by have := (Pipe.newHead p n m).isLt; omega)] at mask
    unfold Pipe.head
    rw [read_back _ _ _ (by decide) (by decide)]
    exact mask
  · rw [countEq,countKeep pre]
    exact le

omit [Kernel.Proofs.NetworkConfig] in
theorem lowerOfStore (pre : Frame FsRun.Records m (s t).cpu.external)
    (post : Frame FsRun.Records (memStore m (Pipe.countAddr p)
      (Pipe.count m p - BitVec.ofNat 32 n)) (s (t+1)).cpu.external)
    (le : n ≤ (Pipe.count m p).toNat) : Lower s p t n := by
  refine ⟨?_,cellsKept pre post (by rw [Pipe.count_nat,Pipe.data_nat]; omega),?_⟩
  · rw [headEq,headEq,headKeep post,headKeep pre]
    unfold Pipe.head
    rw [read_past _ _ _ _ _ (by unfold Separate; rw [Pipe.count_nat,Pipe.head_nat]; omega)]
  · rw [countEq,countEq,countKeep post,countKeep pre]
    have lt := (Pipe.count m p).isLt
    have num : (BitVec.ofNat 32 n).toNat = n := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    unfold Pipe.count
    rw [read_back _ _ _ (by decide) (by decide),
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [num]; exact le)),num]

theorem headRetired (h : SlotModel.HighCert.TrapWitness D J w e sig t (s t) (s (t+1)) o
      x 0x20265b headOp)
    (count : x.regs[12] = Pipe.countAddr p)
    (value : x.regs[0].setWidth 32 = Pipe.newHead p n x.ram)
    (pos : 0 < n) (le : n ≤ (Pipe.count x.ram p).toNat) (cap : n ≤ 4096) :
    (s t).cpu.CPL = 0 ∧ (s t).cpu.RIP = 0x20265b ∧
    (s t).cpu.GPR[12].toNat = (base p + 16).toNat ∧
    (s (t+1)).cpu.RIP = 0x202660 ∧ (s (t+1)).cpu.Event_Blocked.NMI_BLOCKED = false ∧
    Advance s p t n := by
  obtain ⟨rip,_,free,pre,post⟩ := storeWitness h
  refine ⟨h.ready.core.priv,h.same.pc.trans h.ip,?_,rip.trans ?_,free,
    advanceOfStore pre ?_ pos le cap⟩
  · have regs : (s t).cpu.GPR = x.regs := h.same.regs
    rw [regs,count]
    rfl
  · change x.pc + 5 = _
    rw [h.ip]
    rfl
  · have eval : ((headOp.eval x (reading e sig headOp t (s t))).apply x).ram =
        memStore x.ram (Pipe.headAddr p) (Pipe.newHead p n x.ram) := by
      tame_regs [headOp,count,Pipe.head_back,value]
    rw [eval] at post
    exact post

theorem countRetired (h : SlotModel.HighCert.TrapWitness D J w e sig t (s t) (s (t+1)) o
      x 0x202660 countOp)
    (count : x.regs[12] = Pipe.countAddr p)
    (len : x.regs[3] = bump n)
    (le : n ≤ (Pipe.count x.ram p).toNat) :
    (s t).cpu.CPL = 0 ∧ (s t).cpu.RIP = 0x202660 ∧
    (s t).cpu.GPR[12].toNat = (base p + 16).toNat ∧
    (s (t+1)).cpu.RIP = 0x202664 ∧ Lower s p t n := by
  obtain ⟨rip,_,_,pre,post⟩ := storeWitness h
  refine ⟨h.ready.core.priv,h.same.pc.trans h.ip,?_,rip.trans ?_,
    lowerOfStore pre ?_ le⟩
  · have regs : (s t).cpu.GPR = x.regs := h.same.regs
    rw [regs,count]
    rfl
  · change x.pc + 4 = _
    rw [h.ip]
    rfl
  · have eval : ((countOp.eval x (reading e sig countOp t (s t))).apply x).ram =
        memStore x.ram (Pipe.countAddr p) (Pipe.count x.ram p - BitVec.ofNat 32 n) := by
      tame_regs [countOp,subMem32,count,len,Pipe.narrow,Pipe.count]
      all_goals rfl
    rw [eval] at post
    exact post

omit [Kernel.Proofs.NetworkConfig] in
theorem tailHeader (written : Pipe.WriteBytes p m i r)
    (pre : Frame FsRun.Records r (s t).cpu.external) :
    word s p t 12 = (Pipe.head m p).toNat ∧
    word s p t 16 = (Pipe.count m p).toNat := by
  obtain ⟨hd,cnt⟩ := loopHeader written
  rw [headEq,countEq,headKeep pre,countKeep pre,hd,cnt]
  exact ⟨rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem putOfStore (written : Pipe.WriteBytes p m i r)
    (room : (Pipe.count m p).toNat + i < 4096)
    (pre : Frame FsRun.Records r (s t).cpu.external)
    (post : Frame FsRun.Records (memStore r (tailAt m p i) v)
      (s (t+1)).cpu.external) : Put s p t := by
  have addr := Pipe.ring_nat p (Pipe.head m p + Pipe.count m p) i
  have data := Pipe.data_nat p
  have cnt := Pipe.count_nat p
  have hd := Pipe.head_nat p
  unfold tailAt at post
  have fr := singleStore pre post (by omega)
  obtain ⟨oldHead,oldCount⟩ := tailHeader written pre
  refine ⟨countOutside fr (by omega),headOutside fr (by omega),i,?_,?_⟩
  · rw [oldCount]
    exact room
  intro j hj away
  rw [oldHead,oldCount] at away
  apply cellOutside fr hj
  rw [addr,BitVec.toNat_add]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem writeCount (post : Frame FsRun.Records (Pipe.writeRam p n m r)
      (s (t+1)).cpu.external) (room : (Pipe.count m p).toNat + n ≤ 4096) :
    word s p (t+1) 16 = (Pipe.count m p).toNat + n := by
  have stored : Pipe.count (Pipe.writeRam p n m r) p =
      Pipe.count m p + BitVec.ofNat 32 n :=
    read_back _ _ _ (by decide) (by decide)
  rw [countEq,countKeep post,stored,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem raiseOfStore (written : Pipe.WriteBytes p m n r)
    (room : (Pipe.count m p).toNat + n ≤ 4096)
    (pre : Frame FsRun.Records r (s t).cpu.external)
    (post : Frame FsRun.Records (Pipe.writeRam p n m r)
      (s (t+1)).cpu.external) : Raise s p t := by
  have cnt := Pipe.count_nat p
  have hd := Pipe.head_nat p
  have data := Pipe.data_nat p
  have after := writeCount post room
  have before := (tailHeader written pre).2
  unfold Pipe.writeRam at post
  have fr := singleStore pre post (by omega)
  refine ⟨headOutside fr (by omega),?_,by omega,?_⟩
  · intro j hj
    exact cellOutside fr hj (by omega)
  rw [after]
  exact room

end Kernel.Proofs.Direct.ChildRow
