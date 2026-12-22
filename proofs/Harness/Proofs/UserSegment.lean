import Harness.Proofs.WriteCall

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}
open Low (stage Reached reg lo num stride Ordinary)
variable {root q : Word} {l u : Nat} {b : UInt8} {data : Bytes}
variable {len : Nat}
open Low (High Cell callee Called AtCall readTarget writeTarget)
variable {proc src dst ret sp high : Word}

variable {evt : Transfer}

inductive UserSegment (r : KernelRun) (k n : Nat) : Nat → Transfer → Prop where
  | read {d : Pipe} {root high : Word} {len u : Nat}
      (start : Frames r k n → ReadCall r k n root d len)
      (copy : Staged r k n (n+4+7*len) root d len →
        AtCall r (k+(n+4+7*len)+5) root 0x205b90 0x202643 (reg (stage r (k+n)) 4 - 8)
          (reg (stage r (k+n)) 15) (reg (stage r (k+n)) 14) 0x629980 (num len) →
        ToReturn r (k+(n+4+7*len)+5) (k+u) root (reg (stage r (k+n)) 4 - 8) high len) :
      UserSegment r k n (if reg (stage r (k+u)) 0 = 0 then u+7 else u+2)
        (if reg (stage r (k+u)) 0 = 0 then .take d ((current r k n d).peek len) else .idle)
  | write {d : Pipe} {root high : Word} {len u : Nat} {data : Bytes}
      (start : Frames r k n → WriteCall r k n root d len)
      (copy : AtCall r (k+n+3) root 0x205970 0x202863 (reg (stage r (k+n)) 4 - 8)
          (reg (stage r (k+n)) 7) 0x629980 (reg (stage r (k+n)) 2) (num len) →
        FromReturn r (k+n+3) (k+u) root (reg (stage r (k+n)) 4 - 8) high len)
      (source : reg (stage r (k+u)) 0 = 0 →
        HoldsBytes (r.state (k+n)).cpu.external high data ∧ data.length = len) :
      UserSegment r k n (if reg (stage r (k+u)) 0 = 0 then u+4+6+7*len+1 else u+3)
        (if reg (stage r (k+u)) 0 = 0 then .send d data else .idle)

theorem UserSegment.check (h : UserSegment r k n t evt) (o : Ordinary r) (f : Frames r k n) :
    Occurs r k n t evt := by
  cases h with
  | @read d root high len u start copy =>
    obtain ⟨ok,fault⟩ := (start f).execute o copy
    by_cases zero : reg (stage r (k+u)) 0 = 0
    · rw [ite_eq_left zero,ite_eq_left zero]
      exact (ok zero).occurred
    · rw [ite_eq_right zero,ite_eq_right zero]
      exact (fault zero).wait.stop (Nat.le_of_lt_succ (fault zero).strict) (by omega)
  | @write d root high len u data start copy source =>
    obtain ⟨ok,fault⟩ := (start f).execute o copy
    by_cases zero : reg (stage r (k+u)) 0 = 0
    · rw [ite_eq_left zero,ite_eq_left zero]
      obtain ⟨bytes,eq⟩ := source zero
      have event := (ok zero).occurred
      rw [(ok zero).same bytes eq] at event
      exact event
    · rw [ite_eq_right zero,ite_eq_right zero]
      exact (fault zero).wait.stop (Nat.le_of_lt_succ (fault zero).strict) (by omega)

end JobChannel.HTTPS.Agent.Pipes
