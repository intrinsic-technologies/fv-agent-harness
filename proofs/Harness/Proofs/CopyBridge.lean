import Harness.Proofs.CopyProcedure
import Harness.Proofs.PipeReadPermissions
import Harness.Proofs.PipeSyscallExecution

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf sp : Word}
variable {who : Fin 16} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above Area Region HoldsBytes FromReturn ToReturn Stays actor process)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset Flow StackPart Batch Range Moved Mapped Place virtualAt)

theorem scratch_place (cap : n ≤ chunkMax) (lt : i < n) : Place (Pipes.scratch i) := by
  have hi : i < chunkMax := Nat.lt_of_lt_of_le lt cap
  have addr := Pipes.scratchVal hi
  unfold chunkMax at hi
  exact .inl ⟨by omega, by omega⟩

theorem scratch_range {d : Harness.Pipe} (area : Area mem d) (cap : n ≤ chunkMax) :
    Range mem Pipes.scratch n := by
  refine ⟨fun i lt => scratch_place cap lt, ?_, ?_⟩
  · intro i lt
    have hi : i < chunkMax := Nat.lt_of_lt_of_le lt cap
    have addr := Pipes.scratchVal hi
    unfold chunkMax at hi
    exact area (Pipes.scratch i) (.inr ⟨by omega, by unfold chunkMax; omega⟩)
  · intro i lt
    have hi : i < chunkMax := Nat.lt_of_lt_of_le lt cap
    have h0 : (Pipes.scratch 0).toNat < 2^32 := by
      have := Pipes.scratchVal (i := 0) (by decide); omega
    have hI : (Pipes.scratch i).toNat < 2^32 := by
      have := Pipes.scratchVal hi; unfold chunkMax at hi; omega
    rw [virtualAt, ite_eq_left h0, virtualAt, ite_eq_left hI]
    unfold Pipes.scratch num
    rw [show (0x629980 : Word) + BitVec.ofNat 64 0 = 0x629980 from by decide]

theorem user_range (who : Fin 16) (sp : Span live buf.toNat n)
    (res : Resident mem who buf n) : Range mem (userByte who buf) n := by
  refine ⟨fun i lt => userByte_place who sp lt, fun i lt => res i lt, ?_⟩
  intro i lt
  rw [userByte_zero, userByte_shift who sp lt]
  exact linearOffset who sp lt

theorem scratch_apart (who : Fin 16) (sp : Span live buf.toNat n) (cap : n ≤ chunkMax)
    (hi : i < n) (hj : j < n) : Pipes.scratch i ≠ userByte who buf j := by
  have h1 := Pipes.scratchVal (Nat.lt_of_lt_of_le hi cap)
  have h2 := (userByte_bounds who sp hj).1
  unfold chunkMax at cap
  intro eq
  rw [eq] at h1
  omega

theorem fromBatch {d : Harness.Pipe} (who : Fin 16) (sp : Span live buf.toNat n)
    (cap : n ≤ chunkMax) (area : Area mem d) (res : Resident mem who buf n) :
    Batch mem (userByte who buf) Pipes.scratch n := by
  refine ⟨user_range who sp res, scratch_range area cap,
    fun _ hi _ hj eq => scratch_apart who sp cap hj hi eq.symm, ?_⟩
  intro i hi j hj eq
  have h1 := Pipes.scratchVal (Nat.lt_of_lt_of_le hi cap)
  have h2 := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap)
  have natEq := congrArg BitVec.toNat eq
  omega

theorem toBatch {d : Harness.Pipe} (who : Fin 16) (sp : Span live buf.toNat n)
    (cap : n ≤ chunkMax) (area : Area mem d) (res : Resident mem who buf n) :
    Batch mem Pipes.scratch (userByte who buf) n :=
  ⟨scratch_range area cap, user_range who sp res,
    fun _ hi _ hj => scratch_apart who sp cap hi hj,
    fun _ hi _ hj => userByte_inj who sp hi hj⟩

theorem fromBegins (who : Fin 16) (buf : Word) :
    Begins false (userAt (homeOf who) buf) 0x629980 (userByte who buf) Pipes.scratch := by
  refine ⟨?_, ?_⟩
  · simp [userByte_zero]
  · simp only [Bool.false_eq_true, ↓reduceIte, Pipes.scratch]
    rw [show (0x629980 : Word) + BitVec.ofNat 64 0 = 0x629980 from by decide,
      virtualAt, ite_eq_left (by decide)]

theorem toBegins (who : Fin 16) (buf : Word) :
    Begins true (userAt (homeOf who) buf) 0x629980 Pipes.scratch (userByte who buf) := by
  refine ⟨?_, ?_⟩
  · simp only [↓reduceIte, Pipes.scratch]
    rw [show (0x629980 : Word) + BitVec.ofNat 64 0 = 0x629980 from by decide,
      virtualAt, ite_eq_left (by decide)]
  · simp [userByte_zero]

theorem fromReturnOfProcedure {d : Harness.Pipe} (o : Ordinary r)
    (a : AtCall r k root 0x205970 0x202863 sp (Roles.procAddr who) 0x629980 buf (num n))
    (room : Space (r.state k).cpu.external sp 11)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax)
    (area : Area (r.state k).cpu.external d)
    (res : Resident (r.state k).cpu.external who buf n) :
    let l := k + copyCost buf n
    FromReturn r k l root sp (userAt (homeOf who) buf) n ∧ reg (stage r l) 0 = 0 := by
  have batch := fromBatch who span cap area res
  obtain ⟨back, zero, mv⟩ := procedure (d := false) o a (by decide) room map words sparse
    span pos cap batch (fromBegins who buf)
  have spHi := a.cell.hi
  refine ⟨⟨back, mv.flow.order, ?_, mv.flow.quiet, ?_, ?_, ?_⟩, zero⟩
  · intro i lo hi x xlo
    refine mv.flow.tick i lo hi x (by omega) ?_
    rintro (hs | ⟨j, hj, rfl⟩)
    · have := hs.1; omega
    · have := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap)
      unfold chunkMax at cap
      omega
  · intro x xlo hlive
    exact mv.flow.live x (.inl (by omega)) hlive
  · intro x hx
    refine mv.flow.frame x (.inr hx) ?_
    rintro (hs | ⟨j, hj, rfl⟩)
    · have := hs.2
      unfold remoteByte at hx
      omega
    · have := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap)
      unfold chunkMax at cap
      unfold remoteByte at hx
      omega
  · intro _ i ilt
    have lt : i < n := by rwa [Pipes.block_size] at ilt
    refine ⟨(userByte_bounds who span lt).1, ?_⟩
    have copied := mv.copied i lt
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (res i lt)
    have atDst : (r.state (k + copyCost buf n)).cpu.external[Pipes.scratch i]? = some b :=
      copied.trans hb
    change (r.state k).cpu.external[userByte who buf i]? = some (Pipes.block r (k + copyCost buf n) n)[i]
    rw [hb]
    congr 1
    simp only [Pipes.block, List.getElem_ofFn, Pipes.temp, ramReadByte]
    change b = ((r.state (k + copyCost buf n)).cpu.external[Pipes.scratch i]?).getD 0
    rw [atDst]
    rfl

theorem toReturnOfProcedure {d : Harness.Pipe} (o : Ordinary r)
    (a : AtCall r k root 0x205b90 0x202643 sp (Roles.procAddr who) buf 0x629980 (num n))
    (room : Space (r.state k).cpu.external sp 11)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax)
    (area : Area (r.state k).cpu.external d)
    (res : Resident (r.state k).cpu.external who buf n) :
    let l := k + copyCost buf n
    ToReturn r k l root sp (userAt (homeOf who) buf) n ∧ reg (stage r l) 0 = 0 := by
  have batch := toBatch who span cap area res
  obtain ⟨back, zero, mv⟩ := procedure (d := true) o a (by decide) room map words sparse
    span pos cap batch (toBegins who buf)
  refine ⟨⟨back, ⟨mv.flow.order, ?_, mv.flow.quiet⟩, ?_⟩, zero⟩
  · intro i lo hi x xlo
    refine mv.flow.tick i lo hi x xlo ?_
    rintro (hs | ⟨j, hj, rfl⟩)
    · have := hs.1; omega
    · have := (userByte_bounds who span hj).1; omega
  · intro _ i ilt
    have lt : i < n := by rwa [Pipes.block_size] at ilt
    refine ⟨(userByte_bounds who span lt).1, ?_⟩
    have copied := mv.copied i lt
    have hi : i < chunkMax := Nat.lt_of_lt_of_le lt cap
    have addr := Pipes.scratchVal hi
    have liveSrc : ((r.state k).cpu.external[Pipes.scratch i]?).isSome :=
      area (Pipes.scratch i) (.inr ⟨by omega, by unfold chunkMax at hi ⊢; omega⟩)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp liveSrc
    change (r.state (k + copyCost buf n)).cpu.external[userByte who buf i]? =
      some (Pipes.block r k n)[i]
    rw [copied, hb]
    congr 1
    simp only [Pipes.block, List.getElem_ofFn, Pipes.temp, ramReadByte]
    change b = ((r.state k).cpu.external[Pipes.scratch i]?).getD 0
    rw [hb]
    rfl

theorem fromCallSpace (o : Ordinary r) (h : Reached r k root 0x202856)
    (room : Space (r.state k).cpu.external (reg (stage r k) 4) 12) :
    Space (r.state (k+3)).cpu.external (reg (stage r k) 4 - 8) 11 := by
  have d := fromDst o h
  have n := fromLen o d.dest
  have prior : Still r k (k+2) := d.still.trans n.still
  have spEq : reg (stage r (k+2)) 4 = reg (stage r k) 4 :=
    (n.other 4 (by decide)).trans (d.other 4 (by decide))
  have step : Pushed r (k+2) root 0x205970 (reg (stage r k) 4 - 8) 0x202863 :=
    call o n.dest (by rw [spEq]) (room.fst.transport prior.frame)
      0x310d (by constructor; decide; decide; kernel_rfl) (by decide)
  exact room.rest.move fun _ c => step.keep (c.transport prior.frame)

theorem toCallSpace (o : Ordinary r) (h : Reached r k root 0x202630)
    (room : Space (r.state k).cpu.external (reg (stage r k) 4) 12) :
    Space (r.state (k+5)).cpu.external (reg (stage r k) 4 - 8) 11 := by
  have s := toSrc o h
  have p := toProc o s.dest
  have d := toDst o p.dest
  have n := toLen o d.dest
  have prior : Still r k (k+4) := ((s.still.trans p.still).trans d.still).trans n.still
  have spEq : reg (stage r (k+4)) 4 = reg (stage r k) 4 :=
    (n.other 4 (by decide)).trans ((d.other 4 (by decide)).trans
      ((p.other 4 (by decide)).trans (s.other 4 (by decide))))
  have step : Pushed r (k+4) root 0x205b90 (reg (stage r k) 4 - 8) 0x202643 :=
    call o n.dest (by rw [spEq]) (room.fst.transport prior.frame)
      0x354d (by constructor; decide; decide; kernel_rfl) (by decide)
  exact room.rest.move fun _ c => step.keep (c.transport prior.frame)

theorem readStagingLow {d : Harness.Pipe} {len : Nat}
    (s : Pipes.ReadEntry r k l root d len) (o : Ordinary r) :
    ∀ x : Word, x.toNat < 0x220000 →
      (r.state (k + (l + 4 + 7 * len))).cpu.external[x]? = (r.state (k + l)).cpu.external[x]? := by
  have ptr := readCountPtr o s.dest
  have a := s.toWindow.move (t := l+1) ptr.still
  have ready : Pipes.ReadReady r k (l+1) root d len :=
    ⟨a, Nat.le_trans s.ready (Nat.le_of_eq (ptr.below.used d).symm), s.pos, ptr.dest,
      (ptr.other 3 (by decide)).trans s.count, (ptr.other 13 (by decide)).trans s.ring⟩
  obtain ⟨load, start⟩ := ready.load o
  have step : Still r (k+l) (k+(l+4)) := ptr.still.trans load
  have cap := start.cap
  have loopLow : ∀ i ≤ len, ∀ x : Word, x.toNat < 0x220000 →
      (r.state (k + ((l + 4) + 7 * i))).cpu.external[x]? = (r.state (k + (l + 4))).cpu.external[x]? := by
    intro i hi
    induction i with
    | zero => intro _ _; simp
    | succ i ih =>
      intro x xlo
      have prev := start.prefix o (by omega : i ≤ len)
      have h := prev.dest
      rw [Loop.pc, ite_eq_left (by omega : i < len)] at h
      have iter := Pipes.readIteration o h prev.area prev.ring prev.first prev.count prev.idx
        (by omega) cap
      have ilt : i < chunkMax := Nat.lt_of_lt_of_le (by omega) cap
      have sAddr := Pipes.scratchVal ilt
      have stepEq : (r.state (k + (l + 4 + 7 * i) + 7)).cpu.external[x]? =
          (r.state (k + (l + 4 + 7 * i))).cpu.external[x]? := by
        rw [iter.copy.after.frame x (by omega),
          iter.copy.write x (by omega),
          memStore_getElem?_of_ne _ _ _ _ (by
            intro b hblt eq
            have hb : b = 0 := by change b < 1 at hblt; omega
            subst hb
            rw [BitVec.add_zero] at eq
            rw [eq] at sAddr
            omega),
          iter.copy.before.frame x (by omega)]
      rw [show k + (l + 4 + 7 * (i + 1)) = k + (l + 4 + 7 * i) + 7 by omega]
      exact stepEq.trans (ih (by omega) x xlo)
  intro x xlo
  rw [show k + (l + 4 + 7 * len) = k + ((l + 4) + 7 * len) by omega]
  exact (loopLow len (Nat.le_refl _) x xlo).trans (step.frame x (by omega))

structure CopyContext (r : KernelRun) (k : Nat) (root : Word) (who : Fin 16)
    (live : Present) (buf : Word) (len : Nat) : Prop where
  map : Direct.Mapped r k root
  words : BulkRow who (r.state k).cpu.external
  sparse : Sparse (homeOf who) live (r.state k).cpu.external
  span : Span live buf.toNat len
  resident : Resident (r.state k).cpu.external who buf len

theorem writeRuleOfContext {d : Harness.Pipe} {ret asked : Word} {len : Nat}
    (h : Syscall r (k+n) root ret d true buf asked) (o : Ordinary r)
    (w : Pipes.Window r k n d) (route : decision r (k+n) d true asked = .copy len)
    (ctx : CopyContext r (k+n) root (actor d true) live buf len) :
    WriteRule r k n (copyCost buf len) root ret (userAt (homeOf (actor d true)) buf) d buf asked ∧
    status r k (afterWrite n (copyCost buf len)) = 0 := by
  obtain ⟨rfl, pos, fit, body0⟩ := h.workingWrite o w.area route
  have posN : 0 < amount asked := amount_positive pos
  have capN : amount asked ≤ chunkMax := amount_bound asked
  have one : ∀ (body : Body r (k+n) (k+(n+37)) root 0x202856 ret d true buf asked 14 (stride d))
      (callAt : AtCall r (k+(n+40)) root 0x205970 0x202863 (reg (stage r (k+(n+37))) 4 - 8)
        (process d true) 0x629980 buf (num (amount asked))),
      FromReturn r (k+(n+40)) (k+afterWrite n (copyCost buf (amount asked))) root
        (reg (stage r (k+(n+37))) 4 - 8) (userAt (homeOf (actor d true)) buf) (amount asked) ∧
      reg (stage r (k+afterWrite n (copyCost buf (amount asked)))) 0 = 0 := by
    intro body callAt
    have fc := fromCall o body.dest body.room
    have hOver : Over r (k+n) (k+(n+40)) := body.over.trans fc.over
    have hHeld : Held r (k+n) (k+(n+40)) := fc.high.trans body.high
    have spRoom : Space (r.state (k+(n+40))).cpu.external (reg (stage r (k+(n+37))) 4 - 8) 11 :=
      fromCallSpace o body.dest body.space
    have res := fromReturnOfProcedure (d := d) o callAt spRoom
      (ctx.map.keep hHeld) (ctx.words.move hOver.frame) (keptTables hHeld.ram ctx.sparse)
      ctx.span posN capN (hOver.frame.area w.area) (ctx.resident.move ctx.span hHeld.ram)
    unfold afterWrite
    rw [show k + (n + 40 + copyCost buf (amount asked)) = k + (n + 40) + copyCost buf (amount asked) by omega]
    exact res
  constructor
  · unfold WriteRule
    dsimp only
    intro body callAt
    exact (one body callAt).1
  · have fc0 := fromCall o body0.dest body0.room
    have call0 : AtCall r (k+(n+40)) root 0x205970 0x202863 (reg (stage r (k+(n+37))) 4 - 8)
        (process d true) 0x629980 buf (num (amount asked)) := by
      have seen := fc0.seen
      rw [body0.proc, body0.address, body0.cap] at seen
      exact seen
    exact (one body0 call0).2

theorem readRuleOfContext {d : Harness.Pipe} {ret asked : Word} {len : Nat}
    (h : Syscall r (k+n) root ret d false buf asked) (o : Ordinary r)
    (w : Pipes.Window r k n d) (route : decision r (k+n) d false asked = .copy len)
    (ctx : CopyContext r (k+n) root (actor d false) live buf len) :
    let ci := checkCost buf len
    let cj := copyCost buf len
    CheckRule r k n ci root ret d buf asked ∧
    status r k (checkEnd n ci) = 0 ∧
    ReadRule r k n ci cj root ret (userAt (homeOf (actor d false)) buf) d buf asked ∧
    status r k (afterRead n ci cj len) = 0 := by
  obtain ⟨rfl, pos, liveU, _⟩ := h.workingRead o w.area w.bound route
  have pages : Mapping (r.state (k+n)).cpu.external (actor d false) live :=
    ⟨ctx.words.toRow, ctx.sparse⟩
  obtain ⟨chkRule, chkOk⟩ := permission h o w route pages ctx.span
  have checked0 := reachesBuffer h o w route pages ctx.span
  let size := takeCount r (k+n) d asked
  let ci := checkCost buf size
  let cj := copyCost buf size
  let mid := afterCheck n ci
  have posN : 0 < size := by
    have := amount_positive pos
    unfold size takeCount
    omega
  have capN : size ≤ chunkMax := Nat.le_trans (Nat.min_le_right _ _) (amount_bound asked)
  have one : ∀ (chk : Checked r (k+n) (k+mid) root 0x2025fe ret d buf asked)
      (stg : Pipes.Staged r k mid (toAt mid size) root d size)
      (callAt : AtCall r (k+toAt mid size+5) root 0x205b90 0x202643
        (reg (stage r (k+mid)) 4 - 8) (process d false) buf 0x629980 (num size)),
      ToReturn r (k+toAt mid size+5) (k+afterRead n ci cj size) root
        (reg (stage r (k+mid)) 4 - 8) (userAt (homeOf (actor d false)) buf) size ∧
      reg (stage r (k+afterRead n ci cj size)) 0 = 0 := by
    intro chk stg callAt
    have spStg : reg (stage r (k+toAt mid size)) 4 = reg (stage r (k+mid)) 4 :=
      stg.fixed 4 (by decide) (by decide) (by decide) (by decide)
    have spaceAtStg : Space (r.state (k+toAt mid size)).cpu.external
        (reg (stage r (k+toAt mid size)) 4) 12 := by
      rw [spStg]
      exact chk.space.move fun _ c => stg.frame.cell c
    have tc := toCall o stg.dest spaceAtStg.fst
    have spRoom : Space (r.state (k+toAt mid size+5)).cpu.external (reg (stage r (k+mid)) 4 - 8) 11 := by
      rw [←spStg]
      exact toCallSpace o stg.dest spaceAtStg
    have hHeld : Held r (k+n) (k+toAt mid size+5) :=
      tc.high.trans (stg.frame.high.trans chk.high)
    have lowStg := readStagingLow (chk.asRead w pos liveU).toReadEntry o
    have wordsAtCall : BulkRow (actor d false) (r.state (k+toAt mid size+5)).cpu.external :=
      ((ctx.words.move chk.over.frame).preserve lowStg).move tc.over.frame
    have areaAtCall : Area (r.state (k+toAt mid size+5)).cpu.external d :=
      tc.over.frame.area stg.area
    have res := toReturnOfProcedure (d := d) o callAt spRoom
      (ctx.map.keep hHeld) wordsAtCall (keptTables hHeld.ram ctx.sparse)
      ctx.span posN capN areaAtCall (ctx.resident.move ctx.span hHeld.ram)
    unfold afterRead
    rw [show k + (toAt mid size + 5 + cj) = k + toAt mid size + 5 + cj by omega]
    exact res
  refine ⟨chkRule, chkOk, ?_, ?_⟩
  · unfold ReadRule
    dsimp only
    intro chk stg callAt
    exact (one chk stg callAt).1
  · have rc0 := checked0.asRead w pos liveU
    have stg0 := rc0.toReadEntry.staged o
    have spStg0 : reg (stage r (k+toAt mid size)) 4 = reg (stage r (k+mid)) 4 :=
      stg0.fixed 4 (by decide) (by decide) (by decide) (by decide)
    have room0 : Cell (r.state (k+toAt mid size)).cpu.external
        (reg (stage r (k+toAt mid size)) 4 - 8) := by
      rw [spStg0]
      exact stg0.frame.cell checked0.room
    have tc0 := toCall o stg0.dest room0
    have call0 : AtCall r (k+toAt mid size+5) root 0x205b90 0x202643
        (reg (stage r (k+mid)) 4 - 8) (process d false) buf 0x629980 (num size) := by
      have seen : AtCall r (k + toAt mid size + 5) root 0x205b90 0x202643
          (reg (stage r (k + toAt mid size)) 4 - 8)
          (reg (stage r (k + toAt mid size)) 15)
          (reg (stage r (k + toAt mid size)) 14)
          0x629980 (reg (stage r (k + toAt mid size)) 3) := tc0.seen
      have stg0' : Pipes.Staged r k mid (toAt mid size) root d size := stg0
      rw [spStg0,
        stg0'.fixed 15 (by decide) (by decide) (by decide) (by decide),
        stg0'.fixed 14 (by decide) (by decide) (by decide) (by decide),
        stg0'.count, checked0.proc, checked0.address] at seen
      exact seen
    exact (one checked0 stg0 call0).2

theorem syscallComplete {d : Harness.Pipe} {wr : Bool} {ret asked : Word}
    (h : Syscall r (k+n) root ret d wr buf asked) (o : Ordinary r)
    (w : Pipes.Window r k n d)
    (ctx : ∀ len, decision r (k+n) d wr asked = .copy len →
      CopyContext r (k+n) root (actor d wr) live buf len) :
    match decision r (k+n) d wr asked with
    | .stop ticks v =>
      0 < ticks ∧ Pipes.Receipt r k n (n+(ticks-1)) (n+ticks) root ret v d .idle
    | .copy len =>
      0 < len ∧ len ≤ 4096 ∧
      if wr then
        Sent r k n (afterWrite n (copyCost buf len)) root ret
          (userAt (homeOf (actor d true)) buf) d len
      else
        Received r k n (afterRead n (checkCost buf len) (copyCost buf len) len) root ret
          (userAt (homeOf (actor d false)) buf) d len := by
  cases eq : decision r (k+n) d wr asked with
  | stop ticks v =>
    exact ⟨(h.stop o w.area w.bound eq).1, h.silent o w eq⟩
  | copy len =>
    cases wr with
    | true =>
      obtain ⟨wRule, wOk⟩ := writeRuleOfContext h o w eq (ctx len eq)
      have exec := h.execute (i := 0) (j := copyCost buf len)
        (high := userAt (homeOf (actor d true)) buf) o w (by rw [eq]; exact wRule)
      rw [eq] at exec
      obtain ⟨pos, cap, body⟩ := exec
      simp only [↓reduceIte, wOk] at body
      exact ⟨pos, cap, body⟩
    | false =>
      obtain ⟨cRule, cOk, rRule, rOk⟩ := readRuleOfContext h o w eq (ctx len eq)
      have exec := h.execute (i := checkCost buf len) (j := copyCost buf len)
        (high := userAt (homeOf (actor d false)) buf) o w
        (by rw [eq]; exact ⟨cRule, fun _ => rRule⟩)
      rw [eq] at exec
      obtain ⟨pos, cap, body⟩ := exec
      simp only [Bool.false_eq_true, ↓reduceIte, cOk, rOk] at body
      exact ⟨pos, cap, body⟩

theorem writeComplete {d : Harness.Pipe} {ret asked : Word} {data : List UInt8}
    (h : Syscall r (k+n) root ret d true buf asked) (o : Ordinary r)
    (w : Pipes.Window r k n d)
    (route : decision r (k+n) d true asked = .copy data.length)
    (map : Direct.Mapped r (k+n) root)
    (words : BulkRow (actor d true) (r.state (k+n)).cpu.external)
    (sparse : Sparse (homeOf (actor d true)) live (r.state (k+n)).cpu.external)
    (span : Span live buf.toNat data.length)
    (src : HoldsBytes (r.state (k+n)).cpu.external (userAt (homeOf (actor d true)) buf) data) :
    let u := afterWrite n (copyCost buf data.length)
    0 < data.length ∧ data.length ≤ 4096 ∧
    Pipes.Receipt r k n (logSend u data.length) (logSend u data.length + 6)
      root ret (num data.length) d (.send d data) := by
  have ctx : CopyContext r (k+n) root (actor d true) live buf data.length :=
    ⟨map, words, sparse, span, Resident.ofHoldsBytes src rfl⟩
  have exec := syscallComplete h o w (fun len eq => by
    have hlen : len = data.length := Choice.copy.inj (eq.symm.trans route)
    exact hlen ▸ ctx)
  rw [route] at exec
  obtain ⟨pos, cap, sent⟩ := exec
  exact ⟨pos, cap, sent.exactBytes src rfl⟩

theorem readComplete {d : Harness.Pipe} {ret asked : Word} {len : Nat}
    (h : Syscall r (k+n) root ret d false buf asked) (o : Ordinary r)
    (w : Pipes.Window r k n d)
    (route : decision r (k+n) d false asked = .copy len)
    (ctx : CopyContext r (k+n) root (actor d false) live buf len) :
    let u := afterRead n (checkCost buf len) (copyCost buf len) len
    0 < len ∧ len ≤ 4096 ∧
    HoldsBytes (r.state (k+(u+19))).cpu.external (userAt (homeOf (actor d false)) buf)
      ((Pipes.current r k n d).peek len) ∧
    Pipes.Receipt r k n (u+7) (u+19) root ret (num len) d
      (.take d ((Pipes.current r k n d).peek len)) := by
  have exec := syscallComplete h o w (fun len' eq => by
    have hlen : len' = len := Choice.copy.inj (eq.symm.trans route)
    exact hlen ▸ ctx)
  rw [route] at exec
  obtain ⟨pos, cap, rec⟩ := exec
  exact ⟨pos, cap, rec.bytes, rec.result⟩

end Transfer
end JobChannel.HTTPS.Agent.Low
