import Harness.Proofs.ServiceMainReturns
import Harness.Proofs.ServiceSecureTrace
import Harness.Proofs.Broker.MoveExecution

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Secure

inductive Port
  | requestHead
  | requestData
  | replyHead
  | replyData
  | failure

namespace Port

def index : Port → Reg
  | .replyHead | .replyData => 10
  | _ => 8

def fd : Port → Word
  | .requestHead | .requestData => 0
  | _ => 1

def top : Port → Nat
  | .requestHead => 0x49ec
  | .requestData => 0x4a4f
  | .replyHead => 0x4b37
  | .replyData => 0x4b6c
  | .failure => 0x4c3b

def site : Port → Nat
  | .requestHead => 0x4a03
  | .requestData => 0x4a66
  | .replyHead => 0x4b54
  | .replyData => 0x4b89
  | .failure => 0x4c53

def check : Port → Nat
  | .requestData => 0x4a6e
  | p => p.site + 2

def add : Port → Nat
  | .requestHead => 0x4a17
  | .requestData => 0x4a80
  | .replyHead => 0x4b60
  | .replyData => 0x4b95
  | .failure => 0x4c5f

def abort : Port → Nat
  | .requestHead => 0x4bc1
  | .failure => 0x4c68
  | _ => 0x4bd3

def done : Port → Nat
  | .requestHead => 0x4a20
  | .requestData => 0x4a88
  | .replyHead => 0x4b69
  | .replyData => 0x4b9d
  | .failure => 0x4c68

def base (s : X86.State σ) : Port → Word
  | .requestData => gpr s 15
  | .replyData => gpr s 8
  | .failure => gpr s 5 + (-8#64)
  | _ => gpr s 5 + (-46#64)

def limit (s : X86.State σ) : Port → BitVec 32
  | .requestData => dword s 12
  | .replyData => dword s 9
  | _ => 5

def ready (s : X86.State σ) : Port → Prop
  | .requestData | .replyData => dword s 14 = 4096
  | .failure => gpr s 7 = 1
  | _ => True

def used (s : X86.State σ) (p : Port) := (dword s p.index).toNat

def want (s : X86.State σ) (p : Port) := min ((p.limit s).toNat - p.used s) 4096

structure Args (p : Port) (s t : X86.State σ) : Prop where
  syscall : gpr t 0 = p.fd
  descriptor : gpr t 7 = p.fd
  address : gpr t 6 = bump (p.base s) (p.used s)
  count : gpr t 2 = BitVec.ofNat 64 (p.want s)
  kept : Fixed s t

omit [Bindings] in
theorem pin (p : Port) : Slice ServiceElf.image p.site [0x0f,0x05] := by
  cases p
  · exact pinned4a03
  · exact pinned4a66
  · exact pinned4b54
  · exact pinned4b89
  · exact pinned4c53

section
omit [Bindings]
private theorem widen (x : BitVec 32) :
    x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]

private theorem stackAddr (x b d : Word) :
    (x.setWidth 32).setWidth 64 + b + d = bump (b + d) (x.setWidth 32).toNat := by
  rw [BitVec.add_assoc,BitVec.add_comm,widen,bump]

private theorem globalAddr (x b : Word) :
    (x.setWidth 32).setWidth 64 + b = bump b (x.setWidth 32).toNat := by
  rw [BitVec.add_comm,widen,bump]

private theorem smallCount (i : BitVec 32) (lt : i.toNat < 5) :
    ((5 : BitVec 32) - i).setWidth 64 = BitVec.ofNat 64 (min (5 - i.toNat) 4096) := by
  have eq : ((5 : BitVec 32)-i).toNat = min (5 - i.toNat) 4096 := by
    rw [BitVec.toNat_sub,show (5 : BitVec 32).toNat = 5 by rfl]
    omega
  rw [←eq,widen]

private theorem bigCount (n i b : BitVec 32) (lt : i.toNat < n.toNat) (cap : b = 4096) :
    (if !decide ((n-i).toNat < b.toNat) then b else n-i).setWidth 64 =
       BitVec.ofNat 64 (min (n.toNat - i.toNat) 4096) := by
  have eq : (n-i).toNat = n.toNat - i.toNat := by
    rw [BitVec.toNat_sub]
    have := n.isLt
    omega
  subst b
  rw [eq,show (4096 : BitVec 32).toNat = 4096 by rfl]
  by_cases h : n.toNat - i.toNat < 4096
  · rw [decide_eq_true h,Nat.min_eq_left (by omega),←eq]
    exact widen (n-i)
  · rw [decide_eq_false h,Nat.min_eq_right (by omega)]
    rfl

end

variable {p : Port}

theorem toSyscall (atTop : At s p.top) (regs : p.ready s)
    (lt : p.used s < (p.limit s).toNat) :
    ∃ t, Path s t p.site ∧ Args p s t := by
  cases p with
  | requestHead =>
    obtain ⟨t,path,a,b,c,d,k⟩ := readHeader atTop
    exact ⟨_,path,a,b,c.trans (stackAddr _ _ _),d.trans (smallCount _ lt),k⟩
  | requestData =>
    obtain ⟨t,path,a,b,c,d,k⟩ := readQuery atTop
    exact ⟨_,path,a,b,c.trans (globalAddr _ _),d.trans (bigCount _ _ _ lt regs),k⟩
  | replyHead =>
    obtain ⟨t,path,a,b,c,d,k⟩ := writeHeader atTop
    exact ⟨_,path,a,b,c.trans (stackAddr _ _ _),d.trans (smallCount _ lt),k⟩
  | replyData =>
    obtain ⟨t,path,a,b,c,d,k⟩ := writeBatch atTop
    exact ⟨_,path,a,b,c.trans (globalAddr _ _),d.trans (bigCount _ _ _ lt regs),k⟩
  | failure =>
    obtain ⟨t,path,a,b,c,d,k⟩ := writeFailureAgain atTop regs
    exact ⟨_,path,a,b,c.trans (stackAddr _ _ _),d.trans (smallCount _ lt),k⟩

theorem enter (p : Port) (h : At s (p.site+2)) :
    ∃ t, Path s t p.check ∧
      gpr t = match p with
        | .requestData => setReg (gpr s) 13 1
        | _ => gpr s := by
  cases p <;> try exact ⟨_,h.start,rfl⟩
  exact h.start.edit (op := op4a68 h.wide) 0x4a6e 13 1 (pinned4a68 h.wide) h.ip rfl rfl

theorem guard [DataModel σ] (h : At s p.check) :
    ∃ t, Path s t (guarded s p.abort p.add) ∧ gpr t = gpr s := by
  cases p
  · exact readHeaderGuard h
  · exact readQueryGuard h
  · exact writeHeaderGuard h
  · exact writeBatchGuard h
  · exact writeFailureGuard h

def total (p : Port) (s : X86.State σ) := dword s p.index + dword s 0

theorem count [DataModel σ] (h : At s p.add) :
    ∃ t, Path s t (if (p.total s).toNat < (p.limit s).toNat then p.top else p.done) ∧
      gpr t = setReg (gpr s) p.index ((p.total s).setWidth 64) := by
  cases p
  · obtain ⟨t,path,g⟩ := readHeaderCount h
    have eq (n : Nat) : n ≤ 4 ↔ n < 5 := by omega
    simp only [eq] at path
    exact ⟨_,path,g⟩
  · exact readQueryCount h
  · exact writeHeaderCount h
  · exact writeBatchCount h
  · exact writeFailureCount h

end Port
end JobChannel.HTTPS.Agent.ServiceElf.Code
