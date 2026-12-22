import Kernel.Proofs.ProcessPipeCallWindow

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRings (HeadSite Quiet)
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
  {t u : Nat} {b : PlatformState} {p q : ProcessView.Rings.Pipe}
  {m a c : Ram} {r : Fin 16}

private def Elsewhere (r : Fin 16) (d : Addr) : Prop :=
  FsRun.Records d ∧ ¬ Window (Pipe.headAddr r).toNat 8 d

private theorem headerOnly {d : Addr} {v : BitVec 32}
    (pre : Frame FsRun.Records m a)
    (post : Frame FsRun.Records (memStore m d v) c)
    (where_ : d = Pipe.headAddr r ∨ d = Pipe.countAddr r) : Frame (Elsewhere r) a c := by
  have loc : (Pipe.headAddr r).toNat ≤ d.toNat ∧
      d.toNat ≤ (Pipe.headAddr r).toNat + 4 := by
    rcases where_ with rfl | rfl
    · omega
    rw [Pipe.head_nat,Pipe.count_nat]
    omega
  have high := Pipe.head_nat r
  refine Frame.trans (Frame.afterWrite m d v (P := Elsewhere r)
    (fun f hf => (pre f hf.1).symm) (by omega) ?_) (post.mono fun _ h => h.1)
  exact fun f hf lo hi => hf.2 ⟨by omega,by omega⟩

private theorem otherQuiet (fr : Frame (Elsewhere r) (s t).cpu.external (s (t+1)).cpu.external)
    (ne : r.val ≠ (row q).val) : Quiet s t q := by
  have head := Pipe.head_nat r
  have other := Pipe.head_nat (row q)
  have cnt := Pipe.count_nat (row q)
  constructor
  · rw [countEq,countEq]
    apply congrArg BitVec.toNat
    refine fr.load (a := Pipe.countAddr (row q)) (n := 32) ⟨by omega,by omega,?_⟩
    intro a lo hi
    unfold Elsewhere FsRun.Records Window
    omega
  · unfold ProcessRings.head
    rw [headEq,headEq]
    apply congrArg BitVec.toNat
    refine fr.load (a := Pipe.headAddr (row q)) (n := 32) ⟨by omega,by omega,?_⟩
    intro a lo hi
    unfold Elsewhere FsRun.Records Window
    omega
  intro i hi
  have eq : ((0 : BitVec 32).toNat + i) % 4096 = i := by
    change (0+i)%4096 = i
    rw [Nat.zero_add,Nat.mod_eq_of_lt hi]
  rw [← eq,cellEq,cellEq]
  apply ProcessRings.readByte_frame fr
  unfold Elsewhere FsRun.Records Window
  rw [Pipe.ring_nat,Pipe.data_nat]
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem storeOther {D : Addr → Prop} {J : Addr → UInt8 → Prop} {o : StepObs} {x : View}
    (reg : x.regs[12] = Pipe.countAddr r)
    (step : SlotModel.HighCert.TrapWitness D J w e sig t (s t) (s (t+1)) o x 0x20265b headOp ∨
      SlotModel.HighCert.TrapWitness D J w e sig t (s t) (s (t+1)) o x 0x202660 countOp)
    (ne : row q ≠ r) : Quiet s t q ∧ ¬ HeadSite s t q := by
  have diff : r.val ≠ (row q).val := fun bad => ne (Fin.ext bad.symm)
  have apart (regs : (s t).cpu.GPR = x.regs) : ¬ HeadSite s t q := by
    intro site
    have eq := site.2.2.1
    rw [regs,reg,baseEq] at eq
    change (Pipe.countAddr r).toNat = (Pipe.countAddr (row q)).toNat at eq
    rw [Pipe.count_nat,Pipe.count_nat] at eq
    omega
  rcases step with h | h
  · obtain ⟨_,_,_,pre,post⟩ := storeWitness h
    have store : ((headOp.eval x (reading e sig headOp t (s t))).apply x).ram =
        memStore x.ram (Pipe.headAddr r) (x.regs[0].setWidth 32) := by
      tame_regs [headOp,reg,Pipe.head_back]
    rw [store] at post
    exact ⟨otherQuiet (headerOnly pre post (.inl rfl)) diff,apart h.same.regs⟩
  · obtain ⟨_,_,_,pre,post⟩ := storeWitness h
    have store : ((countOp.eval x (reading e sig countOp t (s t))).apply x).ram =
        memStore x.ram (Pipe.countAddr r) (Pipe.count x.ram r - x.regs[3].setWidth 32) := by
      tame_regs [countOp,subMem32,reg,Pipe.count]
      all_goals rfl
    rw [store] at post
    exact ⟨otherQuiet (headerOnly pre post (.inr rfl)) diff,apart h.same.regs⟩

end Kernel.Proofs.Direct.ProcessPipeCall
