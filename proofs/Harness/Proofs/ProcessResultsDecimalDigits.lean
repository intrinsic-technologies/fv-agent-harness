import Harness.Proofs.ProcessResultsDecimalRegions
import Harness.Proofs.ServiceElfDecimal

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ServiceElf.Buffer.Decimal (num amount byte)
open ServiceElf.Http (decimal decimal_length)

structure Loop where
  code : Region
  head : Nat
  done : Nat
  ptr : Reg
  count : Reg
  tmp : Reg
  factor : Reg
  stride : Reg

def unsignedLoop : Loop := ⟨unsignedCode,0x12a0,0x12cd,1,8,11,9,10⟩
def signedLoop : Loop := ⟨signedCode,0x1360,0x138d,8,9,11,10,1⟩
def minusLoop : Loop := ⟨minusCode,0x1460,0x148a,9,10,3,11,1⟩

def Loop.scratch (b : Loop) : List Reg := [0,2,6,b.ptr,b.count,b.tmp]

structure Round (b : Loop) (s t : CPU) (n i : Nat) : Prop where
  route : ToolsTrace.LocalPath b.code s t
  site : Binary.Site b.code t (if n < 10 then b.done else b.head)
  regs : Keep s t b.scratch
  ptr : gpr t b.ptr = gpr s b.ptr - 1
  number : gpr t 6 = num (n/10)
  count : gpr t b.count = amount (i+1)
  mem : t.external = memStore s.external (gpr t b.ptr) (byte n).toBitVec

def Iteration (b : Loop) : Prop :=
  ∀ {s : CPU} {n i : Nat}, Binary.Site b.code s b.head → Loaded s.external →
    n < 2^64 → gpr s 6 = num n → gpr s b.factor = 0xcccccccccccccccd →
    gpr s b.stride = 0x100000000 → gpr s b.count = amount i →
    0x103ef0000 < (gpr s b.ptr).toNat → (gpr s b.ptr).toNat ≤ 0x103ff0000 →
    ∃ t, Round b s t n i

structure Digits (b : Loop) (s t : CPU) (n i : Nat) : Prop where
  route : ToolsTrace.LocalPath b.code s t
  site : Binary.Site b.code t b.done
  regs : Keep s t b.scratch
  ptr : (gpr t b.ptr).toNat + (decimal n).length = (gpr s b.ptr).toNat
  count : gpr t b.count = amount (i + (decimal n).length)
  frame : Changed s.external t.external (SpanAt (gpr t b.ptr) (decimal n).length)
  data : Resident t.external (gpr t b.ptr) (decimal n)

theorem digitsBound (n : Nat) (small : n < 2^64) :
    0 < (decimal n).length ∧ (decimal n).length ≤ 20 := by
  refine ⟨?_,decimal_length (by decide) (by omega)⟩
  rw [decimal]
  split <;> simp

theorem shifted (n : Nat) (small : n ≤ 20) : (amount n).sshiftRight 32 = num n :=
  (show ∀ i : Fin 21, (amount i.val).sshiftRight 32 = num i.val by decide) ⟨n,by omega⟩

theorem digits {b : Loop} (step : Iteration b)
    (magic : b.factor ∉ b.scratch) (stride : b.stride ∉ b.scratch)
    {s : CPU} {n i : Nat} (h : Binary.Site b.code s b.head) (mem : Loaded s.external)
    (small : n < 2^64) (origin : gpr s 6 = num n)
    (factor : gpr s b.factor = 0xcccccccccccccccd)
    (inc : gpr s b.stride = 0x100000000) (count : gpr s b.count = amount i)
    (lo : 0x103ef0000 + (decimal n).length ≤ (gpr s b.ptr).toNat)
    (hi : (gpr s b.ptr).toNat ≤ 0x103ff0000) : ∃ t, Digits b s t n i := by
  induction n using Nat.strongRecOn generalizing s i with
  | ind n ih =>
    have pos := (digitsBound n small).1
    obtain ⟨a,d⟩ := step h mem small origin factor inc count (by omega) hi
    have prev : (gpr a b.ptr).toNat + 1 = (gpr s b.ptr).toNat := by
      rw [d.ptr,BitVec.toNat_sub_of_le (by change 1 ≤ (gpr s b.ptr).toNat; omega)]
      change (gpr s b.ptr).toNat - 1 + 1 = _
      omega
    have delta : Changed s.external a.external (SpanAt (gpr a b.ptr) 1) := by
      rw [d.mem]
      exact change _ _ _ (by omega)
    have value : Resident a.external (gpr a b.ptr) [byte n] := by
      rw [d.mem]
      exact mem.put _ _ (.inr (by omega))
    have atNext := d.site
    by_cases lt : n < 10
    · rw [ite_eq_left lt] at atNext
      have dec : decimal n = [byte n] := by
        rw [decimal,ite_eq_left lt,byte,Nat.mod_eq_of_lt lt]
      exact ⟨a,d.route,atNext,d.regs,by rw [dec]; exact prev,
        by rw [dec]; exact d.count,by rw [dec]; exact delta,by rw [dec]; exact value⟩
    · rw [ite_eq_right lt] at atNext
      have dec : decimal n = decimal (n/10) ++ [byte n] := by
        rw [decimal,ite_eq_right lt]; rfl
      rw [dec,List.length_append,List.length_singleton] at lo
      obtain ⟨t,r⟩ := ih (n/10) (by omega) (i := i+1) atNext (delta.live mem)
        (by omega) d.number ((d.regs _ magic).trans factor) ((d.regs _ stride).trans inc)
        d.count (by omega) (by omega)
      have size := r.ptr
      refine ⟨t,d.route.join r.route,r.site,fun j hj => (r.regs j hj).trans (d.regs j hj),
        by rw [dec,List.length_append,List.length_singleton]; omega,?_,?_,?_⟩
      · rw [r.count,dec,List.length_append,List.length_singleton]
        congr 1; omega
      · rw [dec,List.length_append,List.length_singleton]
        exact (delta.widen (by unfold SpanAt; intros; omega)).trans
          (r.frame.widen (by unfold SpanAt; intros; omega))
      · rw [dec]
        apply r.data.append
        have end_ : bump (gpr t b.ptr) (decimal (n/10)).length = gpr a b.ptr := by
          apply BitVec.eq_of_toNat_eq
          rw [bump_nat _ _ (by omega),size]
        rw [end_]
        exact r.frame.bytes value (by rw [List.length_singleton]; omega)
          (by unfold SpanAt; intros; omega)

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
