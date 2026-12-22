import Kernel.Proofs.NicAdminProbeSites
import Kernel.Proofs.NicAdminReadPlan
import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.FlowCertGuardOps
import Kernel.Proofs.FlowCertGuardFollow
import Kernel.Proofs.RegisterExtra

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

variable {x : View} {n : Nat} {Q : View → Prop} {pc : Addr} {op : Form}

def nextId (m : Ram) := memLoad m 0x62a9e2#64 16 + 1#16
def requestCaps (m : Ram) : Probe := ⟨.cold,nextId m,Reg.caps,.inl rfl⟩
def requestStatus (r : ResetPhase) (m : Ram) : Probe := ⟨r,nextId m,Reg.devSts,.inr rfl⟩

def marked (m : Ram) (id : BitVec 16) :=
  memStore (memStore m 0x62a9e2#64 id) 0x1600000#64 (~~~id)

theorem increment (z : BitVec 16) :
    (z.setWidth 64 + 1#64).setWidth 16 = z + 1#16 := by
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp

theorem complement (z : BitVec 16) :
    (0xfffffffe#32 - z.setWidth 32).setWidth 16 = ~~~(z + 1#16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_sub,BitVec.toNat_setWidth,BitVec.toNat_not,BitVec.toNat_add]
  change (4294967296 - z.toNat % 4294967296 + 4294967294) % 4294967296 % 65536 =
    65535 - (z.toNat + 1) % 65536
  have bound := z.isLt
  rw [Nat.mod_eq_of_lt (show z.toNat < 4294967296 by omega)]
  omega

theorem request_word (q : Probe) :
    q.id.setWidth 32 ||| BitVec.ofNat 32 (q.off * 65536) = BitVec.ofNat 32 q.word := by
  have whole : q.word < 2^32 := Nat.lt_trans q.word_bound (by decide)
  have high : q.off * 65536 < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ q.id.toNat) whole
  have low : q.id.toNat < 2^32 := Nat.lt_trans q.id.isLt (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  have shift : q.off * 65536 = q.off <<< 16 := (Nat.shiftLeft_eq q.off 16).symm
  rw [Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt high,Nat.mod_eq_of_lt whole,Nat.or_comm,
    shift,← Nat.shiftLeft_add_eq_or_of_lt q.id.isLt]
  exact congrArg (· + q.id.toNat) shift.symm

private theorem ordinary (site : Site pc op) (ip : x.pc = pc) (guard : op.guard x)
    (safe : ∀ s, NicExec.SafeJournal (op.eval x s).write.journal)
    (rest : ∀ s, GuardPath n ((op.eval x s).apply x) Q) : GuardPath (n+1) x Q :=
  .issue (.inl ⟨site,safe⟩) ip guard rest

theorem marker_inside : Inside Dma 0x1600000 2 := by
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  change 0x1600000 ≤ p.toNat at lo
  change p.toNat < 0x1600002 at hi
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  omega

theorem sequence_inside : Inside Workspace 0x62a9e2#64 2 := by
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  change 0x62a9e2 ≤ p.toNat at lo
  change p.toNat < 0x62a9e4 at hi
  exact .inl ⟨by omega,by omega⟩

theorem seq_read {d : BitVec 32} (site : Site pc (FsRecovery.Form16.read16 0 (.rip d)))
    (next : Addr) (addr : pc + 7 + d.signExtend 64 = 0x62a9e2#64) (succ : pc + 7 = next)
    (ip : x.pc = pc)
    (cont : GuardPath n ⟨next,x.put 0 ((memLoad x.ram 0x62a9e2#64 16).setWidth 64),
      x.flags,x.ram⟩ Q) : GuardPath (n+1) x Q := by
  refine .noStore site ip ?_ (fun _ => rfl) fun _ => ?_
  · change Inside Inputs (x.pc + 7 + d.signExtend 64) 2
    rw [ip,addr]
    exact sequence_inside.mono fun _ h => .inl h
  · change GuardPath n ⟨x.pc+7,x.put 0
      ((memLoad x.ram (x.pc+7+d.signExtend 64) 16).setWidth 64),x.flags,x.ram⟩ Q
    rw [ip,addr,succ]
    exact cont

theorem seq_write (site : Site pc op) (next : Addr) (tag : Nat) (lt : tag < 32)
    (guard : ∀ y : View, y.pc = pc → op.guard y)
    (eff : ∀ (y : View) (s : Sample), y.pc = pc → op.eval y s =
      ⟨next,y.regs,y.flags,.store 0x62a9e2#64 (y.regs[tag].setWidth 16)⟩)
    (ip : x.pc = pc)
    (cont : GuardPath n ⟨next,x.regs,x.flags,memStore x.ram 0x62a9e2#64
      (x.regs[tag].setWidth 16)⟩ Q) : GuardPath (n+1) x Q := by
  refine ordinary site ip (guard x ip) (fun s => ?_) fun s => ?_
  · rw [eff x s ip]
    exact NicExec.SafeJournal.store (by decide) (by decide)
  · rw [eff x s ip]
    exact cont

theorem put_marker (site : DmaSite pc (dma16 2 (.abs none 0 0x1600000)))
    (next : Addr) (succ : pc+8 = next) (ip : x.pc = pc)
    (cont : GuardPath n ⟨next,x.regs,x.flags,memStore x.ram 0x1600000#64
      (x.regs[2].setWidth 16)⟩ Q) : GuardPath (n+1) x Q := by
  refine GuardPath.issue (.inr site) ip marker_inside fun _ => ?_
  change GuardPath n ⟨x.pc+8,x.regs,x.flags,memStore x.ram 0x1600000#64
      (x.regs[2].setWidth 16)⟩ Q
  rw [ip,succ]
  exact cont

theorem insert_offset {v : BitVec 32} (site : Site pc (PrepPci.orImm32 0xc9 v))
    (next : Addr) (succ : pc + 6 = next) (ip : x.pc = pc)
    (cont : ∀ f, GuardPath n ⟨next,x.put 1 (((x.regs[1].setWidth 32) ||| v).setWidth 64),
      f,x.ram⟩ Q) : GuardPath (n+1) x Q := by
  apply GuardPath.atPc ip
  path_reg site with [PrepPci.orImm32]
  rw [show pc + 6#64 = next from succ]
  exact cont _

theorem offset_encoded {q : Probe} {id : Addr} {v : BitVec 32}
    (lo : id.setWidth 32 = q.id.setWidth 32)
    (hi : v = BitVec.ofNat 32 (q.off * 65536)) :
    ((id.setWidth 32 ||| v).setWidth 64).setWidth 32 = BitVec.ofNat 32 q.word := by
  rw [lo,hi]
  simpa using request_word q

theorem caps_offset {q : Probe} (off : q.off = Reg.caps) :
    0x80000#32 = BitVec.ofNat 32 (q.off * 65536) := by
  rw [off]
  decide

theorem status_offset {q : Probe} (off : q.off = Reg.devSts) :
    0x580000#32 = BitVec.ofNat 32 (q.off * 65536) := by
  rw [off]
  decide

structure Prepared (q : Probe) (next : Addr) (tag : Fin 32) (x y : View) : Prop where
  pc : y.pc = next
  id : y.regs[tag.val].setWidth 16 = q.id
  ecx : y.regs[1].setWidth 32 = BitVec.ofNat 32 q.word
  regs : KeepsRegs [0,1,2,tag.val] x.regs y.regs
  ram : y.ram = marked x.ram q.id

structure BeforeMarker (q : Probe) (next : Addr) (tag : Fin 32) (x y : View) : Prop where
  pc : y.pc = next
  id : y.regs[tag.val].setWidth 16 = q.id
  ecx : y.regs[1].setWidth 32 = q.id.setWidth 32
  dx : y.regs[2].setWidth 16 = ~~~q.id
  regs : KeepsRegs [0,1,2,tag.val] x.regs y.regs
  ram : y.ram = memStore x.ram 0x62a9e2#64 q.id

theorem before_caps (ip : x.pc = 0x208cce) :
    GuardPath 6 x (BeforeMarker (requestCaps x.ram) 0x208cec 15 x) := by
  refine seq_read ip208cce 0x208cd5 (by decide) (by decide) ip ?_
  path_reg ip208cd5 with [PrepMap.lea32X,leaSpec]
  refine seq_write ip208cd9 0x208ce1 15 (by decide) ?_ ?_ rfl ?_
  · intro y h
    direct_regs [store16X,NetRun.dma16X,h]
    exact sequence_inside
  · intro y s h
    direct_regs [store16X,NetRun.dma16X,h]
  path_reg EntryRestore.Nic.ip208ce1 with [ProcRecovery.movzx16X]
  path_direct ip208ce5
  path_reg ip208cea with [PrepMap.sub32,Form.sub_value]
  apply GuardPath.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [requestCaps,nextId,show (15 : Fin 32).val = 15 by rfl,increment]
  · simp [requestCaps,nextId,increment]
  · simp [requestCaps,nextId,complement]
  · intro j hj ne
    change j ∉ [0,1,2,15] at ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2.1,Ne.symm ne.2.2.2]
  · simp [requestCaps,nextId,increment]

theorem mark_caps {y : View}
    (h : BeforeMarker (requestCaps x.ram) 0x208cec 15 x y) :
    GuardPath 2 y (Prepared (requestCaps x.ram) 0x208cfa 15 x) := by
  refine put_marker ip208cec 0x208cf4 (by decide) h.pc ?_
  refine insert_offset ip208cf4 0x208cfa (by decide) rfl fun _ => ?_
  simp only [View.put,index_val,BitVec.reduceToNat]
  apply GuardPath.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simpa [show (15 : Fin 32).val = 15 by rfl] using h.id
  · simpa using offset_encoded (q := requestCaps x.ram) h.ecx (caps_offset rfl)
  · intro j hj ne
    have hreg := h.regs j hj ne
    change j ∉ [0,1,2,15] at ne
    simp at ne
    simp [Ne.symm ne.2.1,hreg]
  · simp only [h.ram,h.dx,marked]

theorem setup_caps (ip : x.pc = 0x208cce) :
    GuardPath 8 x (Prepared (requestCaps x.ram) 0x208cfa 15 x) := by
  exact (before_caps ip).bind (fun _ h => mark_caps h)

theorem before_status (r : ResetPhase) (ip : x.pc = 0x209c60) :
    GuardPath 6 x (BeforeMarker (requestStatus r x.ram) 0x209c7b 3 x) := by
  refine seq_read ip209c60 0x209c67 (by decide) (by decide) ip ?_
  path_reg ip209c67 with [PrepMap.lea32,leaSpec]
  refine seq_write ip209c6a 0x209c71 3 (by decide) ?_ ?_ rfl ?_
  · intro y h
    direct_regs [NicBar.store16,h]
    exact sequence_inside
  · intro y s h
    direct_regs [NicBar.store16,h]
  path_reg EntryRestore.Nic.ip209c71 with [ProcRecovery.movzx16]
  path_direct ip209c74
  path_reg ip209c79 with [PrepMap.sub32,Form.sub_value]
  apply GuardPath.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [requestStatus,nextId,show (3 : Fin 32).val = 3 by rfl,increment]
  · simp [requestStatus,nextId,increment]
  · simp [requestStatus,nextId,complement]
  · intro j hj ne
    change j ∉ [0,1,2,3] at ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2.1,Ne.symm ne.2.2.2]
  · simp [requestStatus,nextId,increment]

theorem mark_status {y : View} (r : ResetPhase)
    (h : BeforeMarker (requestStatus r x.ram) 0x209c7b 3 x y) :
    GuardPath 3 y (fun y => Prepared (requestStatus r x.ram) 0x209c8e 3 x y ∧
      y.regs[0] = 0xa800005c) := by
  refine put_marker ip209c7b 0x209c83 (by decide) h.pc ?_
  refine insert_offset ip209c83 0x209c89 (by decide) rfl fun _ => ?_
  simp only [View.put,index_val,BitVec.reduceToNat]
  path_direct ip209c89
  apply GuardPath.done
  refine ⟨⟨rfl,?_,?_,?_,?_⟩,by simp⟩
  · simpa [show (3 : Fin 32).val = 3 by rfl] using h.id
  · simpa using offset_encoded (q := requestStatus r x.ram) h.ecx (status_offset rfl)
  · intro j hj ne
    have hreg := h.regs j hj ne
    change j ∉ [0,1,2,3] at ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1,hreg]
  · simp only [h.ram,h.dx,marked]

theorem setup_status (r : ResetPhase) (ip : x.pc = 0x209c60) :
    GuardPath 9 x (fun y => Prepared (requestStatus r x.ram) 0x209c8e 3 x y ∧
      y.regs[0] = 0xa800005c) := by
  exact (before_status r ip).bind (fun _ h => mark_status r h)

end Kernel.Proofs.Direct.NicAdmin.Probe
