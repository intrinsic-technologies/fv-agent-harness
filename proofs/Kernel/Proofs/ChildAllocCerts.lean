import Kernel.Proofs.ChildRowBody
import Kernel.Proofs.VisitDescriptorFCerts

namespace Kernel.Proofs.Direct.ChildAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open NetRun.DenialVisit (Widen)
open LoaderBoundary (Avoids)
open SlotModel.VisitDescriptor
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def boot (U : Fin 16 → Prop) (r : Fin 4) : Prop := U ⟨r.val, by omega⟩

def FullRow (p : Fin 16) : Addr → Prop := Window (0x212960 + 4120 * p.val) 4120

theorem FullRow.area {p : Fin 16} {a : Addr} (h : FullRow p a) : FsRun.PipeArea a := by
  have := p.isLt
  unfold FullRow Window at h
  unfold FsRun.PipeArea
  omega

theorem FullRow.body {p : Fin 16} {a : Addr} (h : ChildRow.Body p a) : FullRow p a := by
  unfold ChildRow.Body Window at h
  unfold FullRow Window
  omega

def Protect (U : Fin 16 → Prop) (a : Addr) : Prop :=
  SlotModel.FsRecovery.Close.ReleaseP (boot U) a ∨ ∃ p : Fin 16, U p ∧ FullRow p a

namespace Certs

abbrev ReleaseP (U : Fin 16 → Prop) :=
  Widen (fun a => Protect U a ∨ Window 0x62a9c0 22 a)
abbrev ReleaseAll := ReleaseP (fun _ => True)
abbrev ACert := Registry.PC.Avoid.OtherCert ReleaseAll

variable {U : Fin 16 → Prop}

theorem ReleaseAll.of {p : Addr} (hp : ReleaseP U p) : ReleaseAll p := by
  rcases hp with ((r | ⟨q,_,h⟩) | f) | pas
  · exact .inl (.inl (.inl (SlotModel.FsRecovery.Close.ReleaseAll.of r)))
  · exact .inl (.inl (.inr ⟨q,trivial,h⟩))
  · exact .inl (.inr f)
  · exact .inr pas

theorem kept {p : Addr} (hp : ReleaseP U p) : Registry.PC.DescFJournal.kept p := by
  rcases hp with ((r | ⟨q,_,h⟩) | f) | pas
  · exact .inl (.inl (SlotModel.FsRecovery.Close.ReleaseP.kept r))
  · exact .inl (.inl (.inr (.inr h.area)))
  · exact .inl (.inr f)
  · exact .inr pas

theorem ReleaseP.ofJournal {n : Nat} {x : View} {Q : View → Prop}
    (h : Registry.PC.DescFJournal.Cert n x Q) :
    Registry.PC.Avoid.OtherCert (ReleaseP U) n x Q :=
  h.mono fun _ hp => kept hp

private theorem addRows {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids (PF.ReleaseP (boot U)) (Write.store a v).journal)
    (hi : a.toNat + n/8 ≤ 2^64)
    (miss : ∀ p, U p → ∀ b, Window a.toNat (n/8) b → ¬ FullRow p b) :
    Avoids (ReleaseP U) (Write.store a v).journal := by
  refine ⟨old.1,?_⟩
  rintro b w mem (((r | ⟨p,hp,body⟩) | f) | pas)
  · exact old.2 b w mem (.inl (.inl r))
  · have avoid : Avoids (FullRow p) (Write.store a v).journal :=
      .store old.1 (miss p hp) hi
    exact avoid.2 b w mem body
  · exact old.2 b w mem (.inl (.inr f))
  · exact old.2 b w mem (.inr pas)

theorem avoid_fdArea {a : Addr} {n : Nat} {v : BitVec n} (i : Fin 16)
    (lo : 0x20d210 + 912 * i.val + 776 ≤ a.toNat)
    (hi : a.toNat + n/8 ≤ 0x20d210 + 912 * i.val + 904) :
    Avoids ReleaseAll (Write.store a v).journal := by
  have := i.isLt
  refine addRows (U := fun _ => True) (v := v) (PF.avoid_fdArea i lo hi) (by omega) ?_
  intro p _ b hb body
  unfold FullRow at body
  unfold Window at hb body
  omega

theorem avoid_fileArea {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x211d60 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x212960) :
    Avoids ReleaseAll (Write.store a v).journal := by
  refine addRows (U := fun _ => True) (v := v) (PF.avoid_fileArea lo hi) (by omega) ?_
  intro p _ b hb body
  unfold FullRow at body
  unfold Window at hb body
  omega

theorem avoid_pipeRow {q : Nat} {U : Fin 16 → Prop} {a : Addr} {n : Nat} {v : BitVec n}
    (hq : q < 16)
    (lo : 0x212960 + 0x1018*q ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x212960 + 0x1018*q + 20)
    (out : ∀ r : Fin 16, r.val = q → ¬ U r) :
    Avoids (ReleaseP U) (Write.store a v).journal := by
  refine addRows (U := U) (v := v) (PF.avoid_pipeRow (U := boot U) hq lo hi
    (fun r hr => out ⟨r.val, by omega⟩ hr))
    (by omega) ?_
  intro p hp b hb body
  have ne : p.val ≠ q := fun eq => out p eq hp
  unfold FullRow at body
  unfold Window at hb body
  omega

theorem avoid_high {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (check : decide (0x62a9e2 ≤ a.toNat ∧ a.toNat + n/8 ≤ 2^64) = true) :
    Avoids ReleaseAll (Write.store a v).journal := by
  obtain ⟨lo,hi⟩ := of_decide_eq_true check
  refine addRows (U := fun _ => True) (v := v) (PF.avoid_high mac flag check) hi ?_
  intro p _ b hb body
  have := p.isLt
  unfold FullRow at body
  unfold Window at hb body
  omega

end Certs

open Lean Elab Command

def widenIndices (e : Expr) : Expr :=
  e.replace fun t => do
    guard (t.isAppOfArity ``Fin 1 || t.isAppOfArity ``Fin.val 1)
    let n := t.appArg!
    guard (n == mkNatLit 4 || n == mkRawNatLit 4 ||
      (n.isAppOfArity ``OfNat.ofNat 3 && n.getAppArgs[1]! == mkRawNatLit 4))
    return mkApp t.appFn! (mkNatLit 16)

private def src := `Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF
private def dst := `Kernel.Proofs.Direct.ChildAlloc.Certs

private def translate (env : Environment) (e : Expr) : Expr :=
  (widenIndices e).replace fun t => do
    let .const n us := t | none
    guard (src.isPrefixOf n)
    let name := n.replacePrefix src dst
    guard (env.contains name)
    return .const name us

private partial def replay (n : Name) : StateRefT NameSet CoreM Unit := do
  unless src.isPrefixOf n do return
  if (← get).contains n then return
  modify (·.insert n)
  let env ← getEnv
  let name := n.replacePrefix src dst
  if env.contains name then return
  let some (.thmInfo d) := env.find? n | return
  let type := translate env d.type
  if type == d.type then return
  for c in d.value.getUsedConstants do replay c
  let value := translate (← getEnv) d.value
  try
    addDecl (.thmDecl { name, type, value, levelParams := d.levelParams })
  catch ex =>
    throwError "Allocation certificate failed at {n}\n{ex.toMessageData}"

elab "child_alloc_certs " ids:ident+ : command => liftCoreM do
  discard <| (ids.forM fun id => replay (src ++ id.getId)).run {}

set_option maxHeartbeats 3000000 in
child_alloc_certs frontA flagsBad scansA callA installsA

end Kernel.Proofs.Direct.ChildAlloc
