import Harness.Proofs.BootLayout
import Harness.Proofs.BootStorageFrame
import Harness.Proofs.IrqCoreJournal

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Release
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.KernelRamModel Harness.Spec.Runtime
open Device Low Low.Channel
open Low.Sched (M R)
open Low.IrqLatch (replay)
open scoped X86.Machine.Hardware

variable {r : KernelRun} {k l : Nat} {a : Word} {xs : Stores} {n : Nat}

def Recorded (r : KernelRun) (k : Nat) (xs : Stores) : Prop :=
  letI := binding r k
  r.Covered k ∧
  ∃ t : Cpu, X86.Machine.step (stage r k) = some (.next t) ∧ t.external.storesRev.reverse = xs

theorem Recorded.replay (e : Recorded r k xs) (o : Ordinary r) (x : Word)
    (lo : x.toNat < 0x1600000) : (M r (k+1))[x]? = (IrqLatch.replay (M r k) xs)[x]? := by
  letI := binding r k
  obtain ⟨cov,t,run,rfl⟩ := e
  have eff := IrqLatch.step (L := large.layout) (sb := r.env.staticBindings) (before r k).tsc
    ⟨r.boot.2.1.1,r.boot.2.1.2.2.1⟩ run
  obtain ⟨ys,log,eq⟩ := eff.2.2.2.2
  have cpu : (processor r.env (before r k)).1 = some (.next (raw t)) := by
    have step : Uart.instruction (before r k).cpu (r.env.uartStatus (before r k).stepNum) =
        some (.next t) := run
    unfold processor cpuStep Uart.runCpu
    rw [step]
    rfl
  have log' : t.external.storesRev = ys := log.trans (List.append_nil _)
  refine (Device.outside o.booted cov (x := x) cpu (Direct.Protected.excluded (.inl lo))).trans ?_
  change t.external.ram[x]? = _
  rw [eq,log',stage_ram]

def Avoids (xs : Stores) (x : Word) := ∀ b, (x,b) ∉ xs

theorem Avoids.frame (m : Ram) (h : Avoids xs a) : (replay m xs)[a]? = m[a]? := by
  induction xs generalizing m with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨x,b⟩
    have ne : x ≠ a := fun e => h b (e ▸ List.mem_cons_self)
    refine (ih (m.insert x b) (fun v mem => h v (List.mem_cons_of_mem _ mem))).trans ?_
    rw [Std.ExtHashMap.getElem?_insert,ite_eq_right (mt beq_iff_eq.mp ne)]

theorem replay_live (m : Ram) (x : Word) (xs : Stores) (h : (m[x]?).isSome) :
    ((replay m xs)[x]?).isSome := by
  induction xs generalizing m with
  | nil => exact h
  | cons p xs ih =>
    apply ih (m.insert p.1 p.2)
    rw [Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · exact h

def wordLog (a : Word) (w : BitVec 32) : Stores :=
  (List.range (32/8)).map fun i =>
    (a + BitVec.ofNat 64 i, UInt8.ofNat (w.toNat >>> (8 * i)))

theorem replay_wordLog (m : Ram) (a : Word) (w : BitVec 32) :
    replay m (wordLog a w) = memStore m a w := by
  unfold replay wordLog memStore
  rw [List.foldl_map]
  rfl

def Unwritten (xs : Stores) (a : Word) :=
  ∀ j < 4, Avoids xs (a + BitVec.ofNat 64 j)

def ZeroWrites (xs : Stores) (a : Word) (bytes : Nat) : Prop :=
  ∀ j < bytes, ∀ b, (a + BitVec.ofNat 64 j,b) ∈ xs → b = 0

private theorem replay_zero (m : Ram) (x : Word)
    (zero : ∀ b, (x,b) ∈ xs → b = 0) :
    (replay m xs)[x]? = m[x]? ∨ (replay m xs)[x]? = some 0 := by
  induction xs generalizing m with
  | nil => exact Or.inl rfl
  | cons pair xs ih =>
    obtain ⟨y,v⟩ := pair
    change (replay (m.insert y v) xs)[x]? = _ ∨ (replay (m.insert y v) xs)[x]? = _
    rcases ih (m.insert y v) (fun b hb => zero b (List.mem_cons_of_mem _ hb)) with same|cleared
    · rw [same,Std.ExtHashMap.getElem?_insert]
      split
      · rename_i eq
        obtain rfl := beq_iff_eq.mp eq
        exact .inr (congrArg some (zero v List.mem_cons_self))
      · exact .inl rfl
    · exact .inr cleared

private theorem mask_or {w : Nat} {x y u v : BitVec w}
    (hx : x &&& y = x) (hu : u &&& v = u) :
    (x ||| u) &&& (y ||| v) = x ||| u := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have left := congrArg (fun z : BitVec w => z.getLsbD i) hx
  have right := congrArg (fun z : BitVec w => z.getLsbD i) hu
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_or] at left right ⊢
  exact (by decide : ∀ a b c d : Bool, (a && b) = a → (c && d) = c →
    ((a || c) && (b || d)) = (a || c)) _ _ _ _ left right

theorem ZeroWrites.mask {bits : Nat} (h : ZeroWrites xs a (bits/8)) (m : Ram) :
    memLoad (replay m xs) a bits &&& memLoad m a bits = memLoad (replay m xs) a bits := by
  let chunk (mem : Ram) (j : Nat) :=
    BitVec.ofNat bits (memByte mem (a + BitVec.ofNat 64 j)).toNat <<< (8*j)
  have byte (j : Nat) (lt : j < bits/8) :
      chunk (replay m xs) j &&& chunk m j = chunk (replay m xs) j := by
    let x := a + BitVec.ofNat 64 j
    rcases replay_zero m x (h j lt) with same|zero
    · have eq : memByte (replay m xs) x = memByte m x :=
        congrArg (fun b : Option UInt8 => b.getD 0) same
      change memByte (replay m xs) (a + BitVec.ofNat 64 j) = _ at eq
      unfold chunk
      rw [eq]
      exact BitVec.and_self
    · have eq : memByte (replay m xs) x = 0 := congrArg (fun b : Option UInt8 => b.getD 0) zero
      change memByte (replay m xs) (a + BitVec.ofNat 64 j) = 0 at eq
      unfold chunk
      rw [eq,show (0 : UInt8).toNat = 0 from rfl]
      simp
  let step (mem : Ram) (acc : BitVec bits) (j : Nat) := acc ||| chunk mem j
  have fold (js : List Nat) (valid : ∀ j ∈ js, j < bits/8) (x y : BitVec bits) (sub : x &&& y = x) :
      js.foldl (step (replay m xs)) x &&& js.foldl (step m) y = js.foldl (step (replay m xs)) x := by
    induction js generalizing x y with
    | nil => exact sub
    | cons j js ih =>
      exact ih (fun i hi => valid i (List.mem_cons_of_mem _ hi)) _ _
        (mask_or sub (byte j (valid j List.mem_cons_self)))
  exact fold (List.range (bits/8)) (fun _ => List.mem_range.mp) 0 0 BitVec.and_self

theorem ZeroWrites.load_le {bits : Nat} (h : ZeroWrites xs a (bits/8)) (m : Ram) :
    (memLoad (replay m xs) a bits).toNat ≤ (memLoad m a bits).toNat := by
  have same := congrArg BitVec.toNat (h.mask (bits := bits) m)
  rw [BitVec.toNat_and] at same
  exact same ▸ (Nat.and_le_right (n := (memLoad (replay m xs) a bits).toNat)
    (m := (memLoad m a bits).toNat))

def Publication (xs : Stores) (a : Word) (n : Nat) :=
  Unwritten xs a ∨
    (∃ (pre post : Stores) (i : Fin n),
      xs = pre ++ wordLog a (BitVec.ofNat 32 i.val) ++ post ∧ Unwritten post a) ∨
    ZeroWrites xs a 4

theorem Publication.of_zeroWrites (h : ZeroWrites xs a 4) : Publication xs a n :=
  .inr (.inr h)

theorem Unwritten.keep (h : Unwritten xs a) (m : Ram) :
    memLoad (replay m xs) a 32 = memLoad m a 32 :=
  Sched.loadEq _ _ fun j hj => (h j hj).frame m

theorem Publication.bound (h : Publication xs a n) (m : Ram)
    (old : (memLoad m a 32).toNat < n) : (memLoad (replay m xs) a 32).toNat < n := by
  rcases h with skip|publish|clear
  · rw [skip.keep]; exact old
  · obtain ⟨pre,post,i,rfl,last⟩ := publish
    have split (m : Ram) (x y : Stores) : replay m (x ++ y) = replay (replay m x) y :=
      List.foldl_append
    rw [split,last.keep,split,replay_wordLog,memLoad_memStore _ _ (by decide) (by decide),
      BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) i.isLt
  · exact Nat.lt_of_le_of_lt (ZeroWrites.load_le (bits := 32) clear m) old

theorem Recorded.publish (e : Recorded r k xs) (o : Ordinary r)
    (small : a.toNat+4 ≤ 0x1600000) (h : Publication xs a n)
    (old : (memLoad (M r k) a 32).toNat < n) : (memLoad (M r (k+1)) a 32).toNat < n := by
  have eq : memLoad (M r (k+1)) a 32 = memLoad (IrqLatch.replay (M r k) xs) a 32 := by
    apply Sched.loadEq
    intro j hj
    exact e.replay o _ (by rw [Pipes.small_add (by omega)]; omega)
  rw [eq]
  exact h.bound _ old

end JobChannel.HTTPS.Agent.Release
