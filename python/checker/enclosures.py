"""Closed enclosures of the parameters of one probability block."""
from dataclasses import dataclass, replace
from exact import Q, require
from phase import NoiseBox


@dataclass(frozen=True)
class NoiseTriangle(NoiseBox):
    lower_noise: Q
    upper_noise: Q
    moments: tuple = ()
    rho_lower: Q | None = None
    index_ceiling: Q | None = None  # nonzero noise implies n < ceiling

    def with_index_floor(self, old, new):
        """Scale both variance intercepts from E(old) to E(new) in the same triangle."""
        require(new >= old, "the sample-size lower bound can only increase")
        limit = self.index_ceiling
        if limit is None:
            return self
        if new >= limit:
            return None
        if new == old:
            return self
        factor = (limit-new)/(limit-old)
        return replace(self, noise=self.noise*factor, lower_noise=self.lower_noise*factor,
                       upper_noise=self.upper_noise*factor)


def enclose(rows):
    """Take a coordinatewise outward hull of a nonempty collection of strips."""
    require(bool(rows), "empty probability block")
    return NoiseTriangle(min(r.p_low for r in rows),max(r.p_high for r in rows),
                         max(r.outward_left for r in rows),max(r.outward_right for r in rows),
                         max(r.noise for r in rows),min(r.separation for r in rows),
                         max(r.threshold_minus for r in rows),max(r.threshold_plus for r in rows),
                         max(r.lower_noise for r in rows),max(r.upper_noise for r in rows))
