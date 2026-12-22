import Kernel.Proofs.PrepPciChecks
import Kernel.Proofs.PrepPciForms

namespace Kernel.Proofs.Direct.PrepPci.Check
open X86 X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {pc fall : Addr} {x : View} {c : Check} {w : InitialWorld} {l : Loader}

private theorem first_ok (c : Check) : PrepCert.Verified c.first := by
  cases c with
  | word v => exact cmpEax_prep v
  | masked m _ => exact andEax_prep m
  | clear m => exact testEax_prep m
  | command => exact testAx_prep
  | bridge => exact notEax_prep
  | uart => exact testAl_prep 2

private theorem primary (e : Here pc c.first) : PrepCert.Site pc c.first := by
  refine ⟨first_ok c,?_,e.1,e.2,?_,?_,?_⟩
  · cases c <;> exact PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)
  · cases c with
    | word => exact ⟨5,.bits 0,fun _ => false,rfl⟩
    | masked | clear => exact ⟨5,.bits 1,fun _ => false,rfl⟩
    | command => exact ⟨3,.bits 1,fun _ => false,rfl⟩
    | bridge => exact ⟨2,.pure,fun _ => false,rfl⟩
    | uart => exact ⟨2,.bits 1,fun _ => false,rfl⟩
  · cases c <;> prep_upper
  · cases c <;> prep_df

private theorem extra {op : Form} (which : c.second = some op) (e : Here pc op) :
    PrepCert.Site pc op := by
  cases c <;> simp only [second,Option.some.injEq,reduceCtorEq] at which
  all_goals first | contradiction | subst op
  all_goals
    refine ⟨?_,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
      e.1,e.2,?_,by prep_upper,by prep_df⟩
    · first | exact cmpEax_prep _ | exact testAl_prep _
    · first | exact ⟨5,.bits 0,fun _ => false,rfl⟩ | exact ⟨2,.bits 1,fun _ => false,rfl⟩

def cost (c : Check) : Nat := if c.second.isSome then 2 else 1

private theorem ops (code : c.Code pc fall) (ip : x.pc = pc) :
    PrepCert.Cert w l c.cost x (fun y => ∃ q r, y = c.run x q r) := by
  have guard : c.first.guard x := by cases c <;> trivial
  have nxt (q : Sample) : (c.first.eval x q).pc = next pc c.first := by
    rw [← ip]
    cases c <;> rfl
  have write (q : Sample) : PrepCert.Permit w l (c.first.eval x q).write := by
    cases c <;> trivial
  have tail := code.2.1
  have final := code.2.2.1.1.1
  unfold jcc at final
  unfold cost
  cases eq : c.second with
  | none =>
    rw [eq] at final
    refine PrepCert.Cert.issue (n := 0) (primary code.1) ip guard fun q =>
      ⟨(nxt q).symm ▸ final,write q,.done ⟨q,q,?_⟩⟩
    rw [run,eq]
  | some op =>
    rw [eq] at tail final
    have one := extra eq tail
    refine PrepCert.Cert.issue (n := 1) (primary code.1) ip guard fun q =>
      ⟨(nxt q).symm ▸ one.bytes.1,write q,?_⟩
    let y := (c.first.eval x q).apply x
    have start : y.pc = next pc c.first := nxt q
    have g : op.guard y := by
      cases c <;> simp only [second,Option.some.injEq,reduceCtorEq] at eq
      all_goals first | contradiction | (subst op; trivial)
    refine PrepCert.Cert.issue one start g fun r =>
      ⟨?_,?_,.done ⟨q,r,by rw [run,eq]⟩⟩
    · have step : (op.eval y r).pc = next y.pc op := by
        cases c <;> simp only [second,Option.some.injEq,reduceCtorEq] at eq
        all_goals first | contradiction | (subst op; rfl)
      rw [step,start]
      exact final
    · cases c <;> simp only [second,Option.some.injEq,reduceCtorEq] at eq
      all_goals first | contradiction | (subst op; trivial)

structure Tested (c : Check) (pc : Addr) (value : BitVec 32) (x y : View) : Prop where
  ip : y.pc = c.jcc pc
  ram : y.ram = x.ram
  keep : KeepsRegs [0] x.regs y.regs
  pass : condHolds c.cc (StatusFlags.ofRFLAGS y.flags) = false ↔ c.accept value

theorem certify (code : c.Code pc fall) (ip : x.pc = pc) {value : BitVec 32}
    (eax : x.regs[0] = value.setWidth 64) :
    PrepCert.Cert w l c.cost x (Tested c pc value x) := by
  apply (ops code ip).weaken
  rintro _ ⟨q,r,rfl⟩
  refine ⟨?_,?_,?_,c.pass eax q r⟩
  · rw [← ip]
    cases c <;> rfl
  · cases c <;> rfl
  · intro i hi keep
    have ne : 0 ≠ i := by intro h; exact keep (by simp [h])
    cases c <;> first | rfl | exact Vector.getElem_set_ne (by decide) hi ne

end Kernel.Proofs.Direct.PrepPci.Check
