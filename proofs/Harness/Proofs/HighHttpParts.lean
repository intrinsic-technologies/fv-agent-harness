import Harness.Proofs.HighHttpRead

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def StatusWalk : Prop :=
  ∀ {s : Slot.CPU} {xs ys : Bytes} {k : Nat}, FrameAt s 0x1c09 → LineData s xs ys k →
    ∃ t, LocalPath s t (if xs.take 13 = statusText then 0x1c29 else 0x2164) 0 ∧ Kept s t

def FieldWalk : Prop :=
  ∀ {env : Origin} {s : Slot.CPU} {n k : Nat} {h : Fields} {xs ys : Bytes},
    FrameAt s 0x1c76 → HeaderTop s n h → LineData s xs ys k →
    ∃ t, (Resolution env s t [] [] ∧ nextFields h xs = none) ∨
      ∃ h', Fragment env s t 0x2060 [] ∧ Pending t n h' ∧ nextFields h xs = some h' ∧
        ReadAhead t ys ∧ metaCount t = k

def PayloadRun (env : Origin) (s : Slot.CPU) (pre : Bytes) (f : EntityParser)
    (pending : Bytes) (pos : Nat := pre.length) :=
  ∃ t bs written,
    (Resolution env s t bs (bodyOutput pre (f bs)).1 pos written ∧
      (bodyOutput pre (f bs)).2 = []) ∧ written.Sublist (pending ++ bs.flatten)

def CountedWalk : Prop :=
  ∀ {env : Origin} {s : Slot.CPU} {n k : Nat} {xs : Bytes},
    FrameAt s 0x2176 → BodyStart s (.counted n) xs k → Ready env s →
    PayloadRun env s [] (fun more => data n ⟨xs,more,k⟩) xs

def ChunkedWalk : Prop :=
  ∀ {env : Origin} {s : Slot.CPU} {k : Nat} {xs : Bytes},
    FrameAt s 0x209f → BodyStart s .chunked xs k → Ready env s →
    PayloadRun env s [] (fun more => chunks 8192 0 ⟨xs,more,k⟩) xs

theorem PayloadRun.before {env : Origin} {s t : Slot.CPU} {xs ys pre part raw : Bytes}
    {pos i : Nat} {bs : List Bytes} {f g : EntityParser}
    (h : PayloadRun (env.more bs) t raw g ys (pos+part.length))
    (a : Fragment env s t i bs pos part)
    (sub : (part ++ ys).Sublist (xs ++ bs.flatten))
    (model : ∀ more, bodyOutput pre (f (bs ++ more)) = bodyOutput raw (g more)) :
    PayloadRun env s pre f xs pos := by
  obtain ⟨u,ds,tail,⟨res,consumed⟩,src⟩ := h
  refine ⟨u,bs ++ ds,part ++ tail,?_,stream_join sub src⟩
  rw [model]
  exact ⟨res.concat a,consumed⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
